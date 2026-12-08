> Commands below use the maintained `src/`, `wolfram/`, and `scripts/` trees.
> Generated files belong in `workspace/`. See [repository layout](repository-layout.md).

# Bertini Bethe Continuation Jobs

## Streamlit / Plotly interface

Launch **WBE Studio** in your browser:

```bash
.venv/bin/python -m pip install -e '.[ui]'
python3 scripts/start_studio.py
```

Open <http://localhost:8501> manually. The launcher does not open a browser by
default; pass `--server.headless=false` to enable automatic opening. It binds to
`127.0.0.1`. You can also start it directly:

```bash
.venv/bin/python -m streamlit run streamlit_app.py --server.address=127.0.0.1 --server.headless=true
```

The sidebar provides single-tableau runs, batches by Young diagram or uploaded
list file, tableau/flip comparisons, and checks of saved aggregate CSVs. Edit
numerical settings directly, then click **Run calculation**. **Run details** shows
the validated command before execution. **Live calculation** refreshes the log
and status every second during a run, then stops polling. **Refresh run status**
connects an idle tab to a run started in another tab. **Stop calculation**
terminates the process group. Full log downloads are prepared on request.

The live view is a single **Calculation terminal**. It shows the initial calculation,
each subtableau as a text diagram, and elapsed seconds for equation generation,
large-Lambda expansion, initial solutions, and continuation. Each subtableau ends
with its total calculation time before the next diagram appears.

Batch worker stdout and stderr stream into the same terminal, labelled by entry
number. Completion lines include elapsed time and failures include their original
diagnostics. Stderr alone does not imply failure. The terminal keeps a bounded
recent view; **Download full log** includes the complete run. Worker logs and the
lifecycle journal are also retained alongside the main log.
Ordinary batch commands continue to work without these Studio events.

Batch calculations require Bash 4.3 or newer. On macOS, run `brew install bash`
once, then retry the calculation. The batch launcher automatically uses Homebrew
Bash from `/opt/homebrew/bin/bash` or `/usr/local/bin/bash` when the system Bash
is too old, including when Studio was opened without Homebrew on `PATH`.

In **Results & roots**, choose a folder, CSV, and tableau. **Open reference
results** opens the existing `data/references/` dataset. Enable **Plot all tableaux
in this CSV** to overlay roots from every successful row in the selected file,
including rows beyond the 500-row preview. Colors identify root levels; hovering
shows the tableau and CSV row. Skipped unsuccessful or invalid rows are reported.
Turn this option off to select and compare individual tableaux. Plotly supports zoom, pan,
hover coordinates, level toggles, and SVG export from its toolbar. Enable
**Compare with another result** to overlay two rows, optionally as −A versus B.
The plot uses floating-point display values; **Full precision row** preserves
the original CSV text. Previews load at most 500 rows. Full CSV downloads are
prepared only on request because some aggregate files are large; prepared files
are reused across interactions until the file changes. Use **Refresh
results** to see newly completed files during a batch.

New installations write calculations to `workspace/results/studio/`. Existing saved
settings are stored in `workspace/state/`; older saved paths are migrated
automatically. Uploaded inputs
are stored there as well. One active calculation is shared across browser tabs
on the same server. Jobs survive page refreshes and closing the browser while
the server remains running; reconnect to monitor or stop them. Stop an active
calculation before shutting down the server. Completed outputs and pending batch
snapshots are retained after cancellation.

The interface requires Streamlit and Plotly, with no GTK, PyGObject, or Cairo
dependency. Calculations still use Mathematica's `WolframKernel` and the project's
`.venv` with Bertini. Browsing results and checking saved flips need no solver
startup. The application shortcut starts `scripts/start_studio.py`.
The shortcut template in `scripts/` contains this checkout's absolute path and
must be updated if moved. Generated sharing bundles include the interface.

Interface and job checks:

```bash
.venv/bin/python -m unittest discover -s tests -p 'test_*studio*.py' -v
.venv/bin/python -m unittest discover -s tests -p test_jobs.py -v
```

Implementation references: [Streamlit fragments](https://docs.streamlit.io/develop/api-reference/execution-flow/st.fragment)
for live updates and [Plotly axes](https://plotly.com/python/axes/) for equal-scale complex-plane plots.

This folder runs the Mathematica Bethe workflow, but uses Python/Bertini for
homotopy continuation. There is no Julia fallback in `wolfram/RunSingle.wl`; the backend
is the local script `scripts/continue_lambda0_to_zero.py`.

## Precision and batch output

Bertini coefficients are imported as decimal text and converted directly to the
requested Mathematica working precision. The real-coefficient export rejects
non-finite values and imaginary parts larger than
`tracking_tolerance * max(1, abs(real_part))`. Tracker failures do not publish a
new solution CSV. Output CSVs are published by an atomic rename.

`BERTINI_DEFAULT_PRECISION` sets the starting precision; AMP can subsequently
lower it. Set `BERTINI_MAX_PRECISION_DECREASES=0` to prevent decreases while
allowing precision increases. For example, use this with
`BERTINI_DEFAULT_PRECISION=200` and `BERTINI_WORKING_PRECISION=200` to retain
at least the 200-digit starting precision. The Python tracker exposes the same
control as `--max-precision-decreases 0`. Leaving the setting unset preserves
the existing adaptive behavior. `BERTINI_TIMEOUT` controls the wall-time limit
for each continuation subprocess (default 900 seconds); a longer allowance
can accommodate retained precision without relaxing the tracking tolerance.

`BERTINI_PATH_POWER` controls how the normalized Bertini parameter is mapped to
lambda. The default `1` gives a linear path. For tracking from `6000` to `0`,
power `3` gives `lambda = 6000 * t^3`. With a step cap of `1/200`, the final
step spans at most `0.00075` in lambda. Reverse tracking concentrates steps
near the same endpoint. The Python option is `--path-power`.

For example, run a batch with the cubic schedule and compare the resulting
roots with the flip checker:

```bash
BERTINI_PATH_POWER=3 BERTINI_INITIAL_LAMBDA=6000 \
BERTINI_WORKING_PRECISION=200 BERTINI_DEFAULT_PRECISION=200 \
BERTINI_MAX_PRECISION_DECREASES=0 BERTINI_TRACKING_TOLERANCE=1e-18 \
BERTINI_INITIAL_STEP_SIZE=1/200 BERTINI_MAX_STEP_SIZE=1/200 \
BERTINI_RESULT_SYT_DIR=workspace/results/cubic \
BERTINI_BATCH_STAGE_DIR=workspace/runs/cubic-snapshots \
bash scripts/submit_run_single_jobs.sh --yd '{4,2,1}' --retry-failed

.venv/bin/python -m bae_bertini.flip_checks \
  'workspace/results/cubic/all_SYT_{4,2,1}.csv' --tolerance 1e-10
```

`BERTINI_EXCLUDED_MARKED_POINTS` accepts a Mathematica list of coordinate pairs,
for example `'{{4,1}}'`. `BERTINI_MARKED_POINT_EXCLUSION_MIN_BOXES` sets the first
diagram size where exclusions apply (default 18). An excluded random choice is
replaced by the first remaining minimal admissible marked point, preserving the
random sequence used by later stages. A nonempty exclusion list opts into this
random minimal-point selector; leaving it unset or empty uses the default
Durfee diagonal selector. This changes the algebraic coordinates used to construct
the system; precision, lambda, tracking tolerance and step size are independent.
Excluding every minimal admissible point fails explicitly. `BERTINI_TIMEOUT`
limits the continuation subprocess, not Mathematica's symbolic construction.

Batch jobs save individual snapshots immediately. The launcher consolidates them
after 100 completion waits or 60 seconds at a completion, and always at the end.
Set `RESULT_MERGE_EVERY` or `RESULT_MERGE_INTERVAL` to change these defaults;
`RESULT_MERGE_EVERY=1` requests consolidation after each completion wait.
Pending snapshots remain available for resuming an interrupted batch.
`bae_bertini.results` uses a POSIX file lock that releases when the merger exits.
Its `.flock` file is intentionally retained and should not be deleted during runs.
Set `BERTINI_BATCH_STAGE_DIR` to isolate worker snapshots when a separate
batch for the same shape writes to a different aggregate.

The Bertini path skips exported symbolic Jacobians, duplicate Q-system setup,
muted diagnostic calculations, and polling after the subprocess has exited.
Tracker precision, predictor, and step-size defaults are unchanged.

## Regression checks

From the repository root:

```bash
.venv/bin/python -m unittest discover -s tests -v
WolframKernel -noprompt -script tests/test_precision.wl
WolframKernel -noprompt -script tests/test_asymptotic_start.wl
WolframKernel -noprompt -script tests/test_marked_point_selector.wl
python3 tests/validate_reference_results.py --limit 1 --jobs 1 \
  --output-dir /tmp/bertini-check-321 'data/references/all_SYT_{3,2,1}.csv'
python3 tests/validate_reference_results.py --limit 1 --jobs 1 \
  --output-dir /tmp/bertini-check-421 'data/references/all_SYT_{4,2,1}.csv'
```

Choose fresh output directories. The numerical checks keep reference CSVs intact
and compare roots one-to-one within each nesting level at tolerance `1e-8`.
Generated sharing bundles include runtime sources and tests; historical validation
reports remain in `benchmarks/validation/`.

## Requirements

- Python 3 with `venv`
- `wolframscript` available on `PATH`
- A shell such as `bash`

## Install Python/Bertini

From this folder:

```bash
cd /path/to/BAE_Bertini

python3 -m venv .venv
.venv/bin/python -m pip install --upgrade pip
.venv/bin/python -m pip install -e '.[ui,solver,notebooks]'
```

Check that Bertini imports:

```bash
.venv/bin/python scripts/continue_lambda0_to_zero.py --help
```

The solver extra pins the tested `bertini2==2.0.2`, imported in Python as
`bertini`. A plain `import bertini` does not check the continuation API. If a
run reports `No module named 'bertini.function_tree'`, restore the tested version
in the project environment, then restart the interface:

```bash
.venv/bin/python -m pip install --force-reinstall 'bertini2==2.0.2'
.venv/bin/python scripts/continue_lambda0_to_zero.py --help
```

## Important Files

- `wolfram/RunSingle.wl`: main entry point for one SYT job.
- `scripts/continue_lambda0_to_zero.py`: Python/Bertini path tracker used by `wolfram/RunSingle.wl`.
- `scripts/run.sh`: example high-precision job command.
- `data/references/`: reference result directory; new jobs default to `workspace/results/`.
- `workspace/runs/`: intermediate continuation input and output CSV files.
- `workspace/runs/`: per-run logs and backend outputs.
- `notebooks/plot_bethe_roots.ipynb`: notebook for plotting `BetheRoots` and comparing `-r1` with `r2`.

## Run One SYT Job

Runs choose the diagonal marked point `mP = {d,d}`, where `d` is the size of
the largest square in the current Young diagram (its Durfee square). The choice
is recomputed for each subtableau: `{4,2,1}` uses `{2,2}`, and `{9,4,3,2,1}` uses
`{3,3}`. This deterministic rule gave the fastest measured symbolic setup in
the tested diagrams; it is not a guarantee of globally optimal runtime.
Direct Wolfram workflows can select the previous bosonic rule with
`SetMarkedPointSelector[UseLeftmostBosonicMarkedPoint]`.

Basic command:

```bash
wolframscript -file wolfram/RunSingle.wl '{{1,3,7},{2,5},{4,6}}'
```

For your current example:

```bash
wolframscript -file wolfram/RunSingle.wl '{{1, 2, 3, 4, 5, 10, 11, 12}, {6, 7, 8, 9, 13, 14, 15, 16}}'
```

The plain command uses these defaults:

```text
InitialLambda = 70
TargetLambda = 0
WorkingPrecision = 40
Bertini tracking tolerance = 1e-8
Bertini default precision = Automatic
Bertini max precision = Automatic
Bertini predictor = Automatic
```

## Recommended Safer Settings

For larger tableaux, use a larger starting `lambda0` and higher precision. This
was the setting that fixed the sign-flip branch mismatch in the tested pair:

```bash
BERTINI_INITIAL_LAMBDA=5070 \
BERTINI_WORKING_PRECISION=80 \
BERTINI_DEFAULT_PRECISION=80 \
BERTINI_TRACKING_TOLERANCE=1e-10 \
BERTINI_MAX_PRECISION=1200 \
BERTINI_MAX_NUM_STEPS=300000 \
BERTINI_PREDICTOR=RKCashKarp45 \
wolframscript -file wolfram/RunSingle.wl '{{1, 2, 3, 4, 5, 10, 11, 12}, {6, 7, 8, 9, 13, 14, 15, 16}}'
```

Or run the example script:

```bash
bash scripts/run.sh
```

To keep high-precision results separate:

```bash
BERTINI_RESULT_SYT_DIR=workspace/results/lambda5070 \
BERTINI_INITIAL_LAMBDA=5070 \
BERTINI_WORKING_PRECISION=80 \
BERTINI_DEFAULT_PRECISION=80 \
BERTINI_TRACKING_TOLERANCE=1e-10 \
BERTINI_MAX_PRECISION=1200 \
BERTINI_MAX_NUM_STEPS=300000 \
BERTINI_PREDICTOR=RKCashKarp45 \
wolframscript -file wolfram/RunSingle.wl '{{1,3,4,5,7,10,11,13},{2,6,8,9,12,14,15,16}}'
```

## Run Multiple SYT Jobs

`scripts/submit_run_single_jobs.sh` launches several independent `wolfram/RunSingle.wl` jobs
with a configurable local concurrency limit. It uses the recommended Bertini
settings (`lambda0 = 5070`, precision `80`, tolerance `1e-10`) by default.
Batch jobs keep only the aggregate `all_SYT_<young-diagram>.csv` in the result
directory. Per-job CSVs are staged under `workspace/runs/batch-results`, merged, and
removed automatically. The aggregate CSV is updated atomically after each
completed SYT job, so finished solutions are visible while the batch is still
running.

Generate the SYT list for a Young diagram and run at most eight jobs at once:

```bash
bash scripts/submit_run_single_jobs.sh --yd '{4,3,2,1}' -j 8
```

Use an existing list with one Mathematica-form SYT per line:

```bash
bash scripts/submit_run_single_jobs.sh --list 'data/tableaux/{4,3,2,1}.txt' -j 8
```

Preview commands without starting jobs:

```bash
bash scripts/submit_run_single_jobs.sh --yd '{4,3,2,1}' -j 8 --dry-run
```

For partitioned runs, append the partition number to the Young diagram or use
`--part`. This example runs partition 1 of 9:

```bash
bash scripts/submit_run_single_jobs.sh --yd '{5,4,3,2,1}_1' -n 9 -j 100
```

The launcher skips previously successful and failed tableaux by default. Use
`--retry-failed` to retry failures or `--rerun-existing` to run them all again.
Use `--output FILE` to choose the aggregate CSV path. Use `--cleanup-runs` to remove successful
`workspace/runs/syt-*` work directories after their final CSV has been saved.

To keep intermediate exchange files off project storage, set
`BERTINI_WORK_ROOT` to a temporary directory. Each worker creates a unique
`syt-*` directory below it; an explicit `BERTINI_WORK_DIR` still takes precedence.
Combine this with `--cleanup-runs` and `--no-logs` to remove completed run
directories (including ordinary solver failures) and suppress per-SYT logs.
Final result snapshots still go to persistent staging and are removed only
after merging, so completed results survive job interruption.

It creates these index files in the selected result directory:

```text
all_SYT_<young-diagram>.csv
fail_<young-diagram>.txt
```

If SYT generation is interrupted, the launcher records the lock owner and
automatically removes a lock whose local owner process is no longer running.
Locks created on another host are reclaimed after six hours by default; set
`SYT_LOCK_STALE_SECONDS` to change that interval.

## Runtime Settings

These are the settings for direct runs through `wolfram/RunSingle.wl`. The
batch launcher supplies its own defaults, shown by `--help`.

| Variable | Meaning | Default |
| --- | --- | --- |
| `BERTINI_INITIAL_LAMBDA` | Starting `lambda0` value | `70` |
| `BERTINI_TARGET_LAMBDA` | Target `lambda0` value | `0` |
| `BERTINI_WORKING_PRECISION` | Mathematica working precision for generated data | `100` |
| `BERTINI_TRACKING_TOLERANCE` | Bertini tracker tolerance | `1e-8` |
| `BERTINI_INFINITE_TOLERANCE` | Bertini infinite endpoint tolerance | `1e8` |
| `BERTINI_DEFAULT_PRECISION` | Bertini default multiprecision digits | not passed |
| `BERTINI_MAX_PRECISION` | AMPTracker maximum precision digits | not passed |
| `BERTINI_MAX_PRECISION_DECREASES` | Allowed precision decreases during tracking | not passed |
| `BERTINI_MAX_NUM_STEPS` | Maximum path-tracking steps | not passed |
| `BERTINI_INITIAL_STEP_SIZE` | Initial path step size, for example `1/100` | not passed |
| `BERTINI_MAX_STEP_SIZE` | Maximum step in the normalized path parameter | not passed |
| `BERTINI_PATH_POWER` | Power for the normalized path schedule | `1` |
| `BERTINI_PREDICTOR` | Predictor, for example `RKCashKarp45` | not passed |
| `BERTINI_RESULT_SYT_DIR` | Directory for final SYT CSVs | `workspace/results` |
| `BERTINI_TIMEOUT` | Backend timeout in seconds | `900` |

## Outputs

Each successful job writes a final CSV in the result directory. For example:

```text
workspace/results/{{1, 2, 3, 4, 5, 10, 11, 12}, {6, 7, 8, 9, 13, 14, 15, 16}}.csv
```

Useful columns include:

- `SucceededQ`: whether the workflow succeeded.
- `Tableau`: the SYT that was run.
- `BetheRoots`: the final roots.
- timing and diagnostic columns from the Mathematica workflow.

If a job fails, check the newest directory under `workspace/runs/` for backend stdout,
stderr, timing files, and the intermediate CSV passed to Bertini.

## Direct CSV Continuation

You can also call the Python Bertini driver directly on a CSV. The input CSV
must contain the columns used by this project, especially:

- `var`
- `Initialvar`
- `expression`
- `lambda0`

Example:

```bash
.venv/bin/python -m bae_bertini.continuation examples/continuation/initial_data_5070.csv \
  --target 0 \
  --default-precision 80 \
  --tracking-tolerance 1e-10 \
  --max-precision 1200 \
  --max-num-steps 300000 \
  --predictor RKCashKarp45
```

To write the old Julia-compatible output format:

```bash
.venv/bin/python -m bae_bertini.continuation examples/continuation/initial_data_5070.csv \
  --legacy-output \
  --output /tmp/bertini_solution.csv \
  --timing-file /tmp/bertini_timing.csv
```

## Plot Bethe Roots

Open `notebooks/plot_bethe_roots.ipynb` with the `.venv` kernel. It can:

- parse Mathematica-style complex numbers from the `BetheRoots` column;
- plot one SYT result CSV;
- compare two CSVs in the style of Mathematica `ComplexListPlot[{-r1, r2}]`.

For sign-flip checks, set:

```python
path_r1 = Path('workspace/results/lambda5070/file1.csv')
path_r2 = Path('workspace/results/lambda5070/file2.csv')

fig, ax, comparison = plot_flipped_bethe_roots(path_r1, path_r2, annotate=False)
plt.show()
```

## Cross-check an SYT and Its Flip

Run an SYT and its KKR flip concurrently with Bertini, then compare
`Roots[SYT]` with `-Roots[FlipSYT]` using symmetric Hausdorff distance:

```bash
bash scripts/crosscheck.sh '{{1,3},{2}}'
```

Both the original and flipped SYT result CSVs are saved permanently in
`workspace/results/`. Set `CROSSCHECK_RESULT_SYT_DIR` to use another destination.
The final Hausdorff calculation is performed by lightweight Python code,
avoiding an additional Wolfram kernel startup.

The default pass tolerance is `1e-5`. Override it or retain all temporary CSVs
and logs with:

```bash
bash scripts/crosscheck.sh --tolerance 1e-8 --keep-workdir '{{1,3},{2}}'
```

The command exits with status `0` when the distance satisfies the tolerance,
`1` when it does not, and `2` for an input or execution error.

## Reverse Continuation Check

Test whether the continuation is reversible for one SYT. The command solves the
SYT from `BERTINI_INITIAL_LAMBDA` to `BERTINI_TARGET_LAMBDA`, and then uses the
target solution as the start point for a continuation back to the starting λ.
It compares the returned solution with the original starting solution using the
symmetric Hausdorff distance between the variable values, treated as complex point sets:

```bash
BERTINI_INITIAL_LAMBDA=100 .venv/bin/python -m bae_bertini.reverse_check \
  --tolerance 1e-8 '{{1,3},{2}}'
```

In WBE Studio, choose **Tableau + reverse continuation**. The reverse leg starts
from the target solution saved by the forward run, so the forward path is not
tracked twice. It uses the same tracker settings and `BERTINI_TIMEOUT`. The report
shows `ReverseStatus`, `Distance` (Hausdorff), and `MaxVariableDifference` (the
matching variable-by-variable distance). A failed or timed-out reverse leg is reported
as `Passed=False` without a distance. The forward Bethe-root CSV is saved as
usual. The report, the reverse input and output CSVs, and the forward run files are
stored in `workspace/runs/reverse-*/`. The exit status is `0` when `Distance` is within the
tolerance and `1` otherwise.

## Branch Jump Note

If two symmetry-related tableaux should have roots `A` and `-A`, but the results
do not match, the tracker may have followed different branches. In the tests in
this folder, increasing the starting parameter from `lambda0 = 70` to
`lambda0 = 5070` and using the high-precision settings above made the pair match
with zero reported difference.
