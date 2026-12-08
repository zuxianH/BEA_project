#!/usr/bin/env bash
set -euo pipefail

# macOS ships Bash 3.2; this batch runtime uses associative arrays and supports Bash 4.3+.
if ((BASH_VERSINFO[0] < 4 || (BASH_VERSINFO[0] == 4 && BASH_VERSINFO[1] < 3))); then
  for batch_bash in "$(command -v bash)" "/opt/homebrew/bin/bash" "/usr/local/bin/bash"; do
    if [[ -x "$batch_bash" ]] && "$batch_bash" -c \
      '((BASH_VERSINFO[0] > 4 || (BASH_VERSINFO[0] == 4 && BASH_VERSINFO[1] >= 3)))'; then
      exec "$batch_bash" "$0" "$@"
    fi
  done
  printf 'Error: batch calculations require Bash 4.3 or newer (running %s).\n' "$BASH_VERSION" >&2
  printf 'On macOS, install it with: brew install bash\nThen retry the calculation in Studio.\n' >&2
  exit 1
fi

source "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/paths.sh"
WOLFRAM_KERNEL="${WOLFRAM_KERNEL:-WolframKernel}"
RUN_SINGLE="$ROOT_DIR/wolfram/RunSingle.wl"
PYTHON_EXECUTABLE="$ROOT_DIR/.venv/bin/python"
if [[ ! -x "$PYTHON_EXECUTABLE" ]]; then
  PYTHON_EXECUTABLE="${PYTHON_EXECUTABLE_OVERRIDE:-python3}"
fi

BERTINI_INITIAL_LAMBDA="${BERTINI_INITIAL_LAMBDA:-700}"
BERTINI_TARGET_LAMBDA="${BERTINI_TARGET_LAMBDA:-0}"
BERTINI_WORKING_PRECISION="${BERTINI_WORKING_PRECISION:-200}"
BERTINI_DEFAULT_PRECISION="${BERTINI_DEFAULT_PRECISION:-200}"
BERTINI_TRACKING_TOLERANCE="${BERTINI_TRACKING_TOLERANCE:-1e-12}"
BERTINI_INFINITE_TOLERANCE="${BERTINI_INFINITE_TOLERANCE:-1e30}"
BERTINI_MAX_PRECISION="${BERTINI_MAX_PRECISION:-1200}"
BERTINI_MAX_NUM_STEPS="${BERTINI_MAX_NUM_STEPS:-500000}"
BERTINI_MAX_STEP_SIZE="${BERTINI_MAX_STEP_SIZE:-1/200}"
BERTINI_MAX_NEWTON_ITERATIONS="${BERTINI_MAX_NEWTON_ITERATIONS:-4}"
BERTINI_PREDICTOR="${BERTINI_PREDICTOR:-RKCashKarp45}"
SYT_LOCK_STALE_SECONDS="${SYT_LOCK_STALE_SECONDS:-21600}"
RESULT_MERGE_EVERY="${RESULT_MERGE_EVERY:-100}"
RESULT_MERGE_INTERVAL="${RESULT_MERGE_INTERVAL:-60}"
RESULT_SYT_DIR="${BERTINI_RESULT_SYT_DIR:-$RESULTS_DIR}"
if [[ "$RESULT_SYT_DIR" != /* ]]; then
  RESULT_SYT_DIR="$ROOT_DIR/$RESULT_SYT_DIR"
fi
BERTINI_RESULT_SYT_DIR="$RESULT_SYT_DIR"
export BERTINI_INITIAL_LAMBDA BERTINI_TARGET_LAMBDA
export BERTINI_WORKING_PRECISION BERTINI_DEFAULT_PRECISION
export BERTINI_TRACKING_TOLERANCE BERTINI_INFINITE_TOLERANCE BERTINI_MAX_PRECISION
export BERTINI_MAX_NUM_STEPS BERTINI_MAX_STEP_SIZE
export BERTINI_MAX_NEWTON_ITERATIONS BERTINI_PREDICTOR BERTINI_RESULT_SYT_DIR

LIST_FILE=""
OUTPUT_FILE=""
YD=""
MAX_JOBS=1
LOG_DIR="$LOGS_DIR/RunSingle"
LOG_DIR_SET=0
LOGS_ENABLED=1
DRY_RUN=0
SKIP_EXISTING=1
RETRY_FAILED=0
CLEANUP_RUNS=0
PART_INDEX=""
PART_COUNT=9

declare -A completed_tableaux=()
declare -A failed_tableaux=()

usage() {
  cat <<'USAGE'
Usage:
  bash scripts/submit_run_single_jobs.sh --yd '{2,2,1}' -j 8
  bash scripts/submit_run_single_jobs.sh --yd '{5,4,3,2,1}_1' -j 100
  bash scripts/submit_run_single_jobs.sh --yd '{5,4,3,2,1}_1' -n 9 -j 100
  bash scripts/submit_run_single_jobs.sh --list data/tableaux/{2,2,1}.txt -j 8

Options:
  --yd YD              Young diagram in Mathematica InputForm, e.g. '{2,2,1}'.
                       Add _N suffix to run partition N of 9, e.g. '{5,4,3,2,1}_4'.
                       Creates/updates data/tableaux/{2,2,1}.txt if --list is absent.
  --list FILE          Text file with one SYT per line. If --yd is absent,
                       the Young diagram is inferred from the first SYT entry.
  --output FILE        Aggregate CSV path (relative paths use the project root).
                       Default: <result directory>/all_SYT_<young-diagram>.csv.
  --part N             Run only partition N. Equivalent to --yd '{...}_N'.
  -n, --parts N        Number of partitions. Default: 9.
  -j, --jobs N         Maximum simultaneous RunSingle.wl jobs. Default: 1.
  --logs DIR           Directory for stdout/stderr logs. Default: workspace/logs/RunSingle,
                       or workspace/logs/RunSingle/<YD>_part_<N>_of_<M> for partitioned runs.
  --no-logs            Do not write per-SYT stdout/stderr logs under workspace/logs/RunSingle.
                       Job output is redirected to /dev/null.
  --rerun-existing     Submit jobs even when the result directory contains a
                       successful row or failed row for the SYT.
  --retry-failed       Retry failed SYTs while continuing to skip successful SYTs.
  --cleanup-runs       Delete each successful workspace/runs/syt-* work directory after
                       its temporary batch result CSV has been saved.
  --dry-run            Print commands without submitting jobs.
  -h, --help           Show this help.

Environment:
  WOLFRAM_KERNEL       Wolfram executable to use. Default: WolframKernel.
  BERTINI_INITIAL_LAMBDA       Default: 700.
  BERTINI_TARGET_LAMBDA        Default: 0.
  BERTINI_WORKING_PRECISION    Default: 200.
  BERTINI_DEFAULT_PRECISION    Default: 200.
  BERTINI_TRACKING_TOLERANCE   Default: 1e-12.
  BERTINI_INFINITE_TOLERANCE   Default: 1e30.
  BERTINI_MAX_PRECISION        Default: 1200.
  BERTINI_MAX_NUM_STEPS        Default: 500000.
  BERTINI_MAX_STEP_SIZE        Default: 1/200.
  BERTINI_PATH_POWER           Default: 1 (linear parameter path).
  BERTINI_MAX_NEWTON_ITERATIONS Default: 4.
  BERTINI_PREDICTOR            Default: RKCashKarp45.
  BERTINI_RESULT_SYT_DIR       Default: <project directory>/workspace/results.
  BERTINI_BATCH_STAGE_DIR      Optional private directory for worker snapshots.
  SYT_LOCK_STALE_SECONDS       Age for reclaiming remote locks. Default: 21600.
  RESULT_MERGE_EVERY          Merge after this many completion waits. Default: 100.
  RESULT_MERGE_INTERVAL       Merge after this many seconds at a completion. Default: 60.
                             A final merge always runs; snapshots remain resumable.
USAGE
}

die() {
  printf 'Error: %s\n' "$*" >&2
  exit 1
}

quote_cmd() {
  printf '%q ' "$@"
  printf '\n'
}

input_form_key() {
  printf '%s' "$1" | tr -d '[:space:]'
}

parse_yd_partition_suffix() {
  local raw_yd="$1"

  if [[ "$raw_yd" =~ ^(.+)_([1-9][0-9]*)$ ]]; then
    YD="${BASH_REMATCH[1]}"
    if [[ -n "$PART_INDEX" && "$PART_INDEX" != "${BASH_REMATCH[2]}" ]]; then
      die "partition specified twice with different values: _${BASH_REMATCH[2]} and --part $PART_INDEX"
    fi
    PART_INDEX="${BASH_REMATCH[2]}"
  else
    YD="$raw_yd"
  fi
}

aggregate_result_file_for_yd() {
  local yd="$1"
  printf '%s/all_SYT_%s.csv\n' "$RESULT_SYT_DIR" "$(input_form_key "$yd")"
}

fail_result_file_for_yd() {
  local yd="$1"
  printf '%s/fail_%s.txt\n' "$RESULT_SYT_DIR" "$(input_form_key "$yd")"
}

generate_syt_list() {
  local yd="$1"
  local output_file="$2"
  local generator
  local status

  mkdir -p "$(dirname "$output_file")"
  generator="$(mktemp "${TMPDIR:-/tmp}/generate-syt-list.XXXXXX.wl")"
  cat > "$generator" <<'WL'
Off[FrontEndObject::notavail];
Needs["Combinatorica`"];

args = Take[$CommandLine, -3];
yd = Quiet@Check[ToExpression[args[[1]], InputForm], $Failed];
outputFile = args[[2]];
cacheDirectory = args[[3]];

If[! MatchQ[yd, {__Integer}],
  Print["Invalid Young diagram: ", args[[1]]];
  Exit[1]
];

If[! DirectoryQ[cacheDirectory],
  CreateDirectory[cacheDirectory, CreateIntermediateDirectories -> True]
];

key = StringReplace[ToString[yd, InputForm], WhitespaceCharacter .. -> ""];
cacheFile = FileNameJoin[{cacheDirectory, key <> ".wxf"}];

cached = If[FileExistsQ[cacheFile],
  Quiet@Check[Import[cacheFile, "WXF"], $Failed],
  $Failed
];

allSYT = Replace[
  cached,
  {
    assoc_Association :> Lookup[assoc, "Tableaux", $Failed],
    other_ :> other
  }
];

If[! ListQ[allSYT],
  allSYT = Combinatorica`Tableaux[yd];
  Export[
    cacheFile,
    <|
      "YoungDiagram" -> yd,
      "Tableaux" -> allSYT,
      "Count" -> Length[allSYT],
      "SavedAt" -> DateString[{"ISODate", "T", "Time"}]
    |>,
    "WXF"
  ];
];

Export[
  outputFile,
  StringRiffle[ToString[#, InputForm] & /@ allSYT, "\n"] <> "\n",
  "Text"
];

Print["SYT list: ", outputFile];
Print["SYT count: ", Length[allSYT]];
WL

  if "$WOLFRAM_KERNEL" -noprompt -script "$generator" "$yd" "$output_file" "$TABLEAUX_DIR"; then
    status=0
  else
    status=$?
  fi
  rm -f "$generator"
  return "$status"
}

release_syt_list_lock() {
  local lock_dir="$1"

  rm -f "$lock_dir/owner"
  rmdir "$lock_dir" 2>/dev/null || true
}

syt_list_lock_is_stale() {
  local lock_dir="$1"
  local owner_file="$lock_dir/owner"
  local owner_host=""
  local owner_pid=""
  local owner_started=""
  local current_host
  local now
  local modified
  local age

  current_host="$(hostname)"
  now="$(date +%s)"
  modified="$(stat -c %Y "$lock_dir" 2>/dev/null || printf '%s' "$now")"
  age=$((now - modified))

  if [[ -r "$owner_file" ]]; then
    IFS=$'\t' read -r owner_host owner_pid owner_started < "$owner_file" || true
    if [[ "$owner_host" == "$current_host" ]]; then
      if [[ "$owner_pid" =~ ^[1-9][0-9]*$ ]]; then
        ! kill -0 "$owner_pid" 2>/dev/null
        return
      fi
      ((age >= 10))
      return
    fi

    if [[ "$owner_host" != "$current_host" && "$age" -ge "$SYT_LOCK_STALE_SECONDS" ]]; then
      return 0
    fi
    return 1
  fi

  # Older versions created empty lock directories. Give a new owner a moment
  # to write its metadata, then reclaim an abandoned empty lock.
  ((age >= 10))
}

ensure_syt_list() {
  local yd="$1"
  local output_file="$2"
  local lock_dir="${output_file}.lock"
  local status

  if [[ -s "$output_file" ]]; then
    printf 'Using existing SYT list: %s\n' "$output_file"
    return 0
  fi

  while ! mkdir "$lock_dir" 2>/dev/null; do
    if [[ -s "$output_file" ]]; then
      printf 'Using existing SYT list: %s\n' "$output_file"
      return 0
    fi
    if syt_list_lock_is_stale "$lock_dir"; then
      printf 'Removing stale SYT list lock: %s\n' "$lock_dir"
      release_syt_list_lock "$lock_dir"
      continue
    fi
    printf 'Waiting for SYT list lock: %s\n' "$lock_dir"
    sleep 5
  done

  printf '%s\t%s\t%s\n' "$(hostname)" "$$" "$(date +%s)" > "$lock_dir/owner"
  trap 'release_syt_list_lock "$lock_dir"' EXIT INT TERM

  if [[ -s "$output_file" ]]; then
    release_syt_list_lock "$lock_dir"
    trap - EXIT INT TERM
    printf 'Using existing SYT list: %s\n' "$output_file"
    return 0
  fi

  if generate_syt_list "$yd" "$output_file"; then
    status=0
  else
    status=$?
  fi
  release_syt_list_lock "$lock_dir"
  trap - EXIT INT TERM
  return "$status"
}

resolve_yd_from_list() {
  local list_file="$1"

  "$PYTHON_EXECUTABLE" - "$list_file" <<'PY'
import ast
import sys

list_file = sys.argv[1]
entry = None
with open(list_file, encoding='utf-8') as handle:
    for raw_line in handle:
        line = raw_line.strip()
        if line and not line.startswith('#'):
            entry = line
            break

if entry is None:
    raise SystemExit(f"No SYT entries found in list file: {list_file}")

try:
    tableau = ast.literal_eval(entry.replace('{', '[').replace('}', ']'))
except Exception as exc:  # pragma: no cover
    raise SystemExit(f"Invalid SYT entry in list file: {entry}\n{exc}") from exc

if not isinstance(tableau, list) or not tableau or any(
    not isinstance(row, list) or not row or any(not isinstance(value, int) for value in row)
    for row in tableau
):
    raise SystemExit(f"Invalid SYT entry in list file: {entry}")

print('{' + ','.join(str(len(row)) for row in tableau) + '}')
PY
}

count_syt_entries() {
  local list_file="$1"
  local count=0
  local line

  while IFS= read -r line || [[ -n "$line" ]]; do
    [[ -n "${line//[[:space:]]/}" ]] || continue
    [[ "$line" =~ ^[[:space:]]*# ]] && continue
    count=$((count + 1))
  done < "$list_file"

  printf '%d\n' "$count"
}

load_completed_tableaux_map() {
  local result_dir="$1"
  local aggregate_file="$2"
  local target_yd="$3"
  local tableau_key

  while IFS= read -r tableau_key || [[ -n "$tableau_key" ]]; do
    [[ -n "$tableau_key" ]] || continue
    completed_tableaux["$tableau_key"]=1
  done < <(
    "$PYTHON_EXECUTABLE" - "$result_dir" "$aggregate_file" "$target_yd" <<'PY'
import csv
import sys
from pathlib import Path

result_dir = Path(sys.argv[1])
aggregate_file = Path(sys.argv[2])
target_yd = ''.join(sys.argv[3].split())
paths = []
if result_dir.is_dir():
    paths.extend(
        path for path in result_dir.glob('*.csv')
        if not path.name.startswith('all_SYT_')
    )
if aggregate_file.is_file():
    paths.append(aggregate_file)

seen = set()
for path in paths:
    try:
        with path.open(newline='', encoding='utf-8') as handle:
            reader = csv.DictReader(handle)
            for row in reader:
                yd = ''.join((row.get('YoungDiagram') or '').split())
                if yd != target_yd:
                    continue
                succeeded = (row.get('SucceededQ') or '').strip().lower()
                if succeeded not in {'true', '1', 'yes'}:
                    continue
                tableau = ''.join((row.get('Tableau') or '').split())
                if tableau and tableau not in seen:
                    seen.add(tableau)
                    print(tableau)
    except (OSError, csv.Error, UnicodeError):
        continue
PY
  )
}

load_failed_tableaux_map() {
  local result_dir="$1"
  local fail_file="$2"
  local target_yd="$3"
  local tableau_key

  while IFS= read -r tableau_key || [[ -n "$tableau_key" ]]; do
    [[ -n "$tableau_key" ]] || continue
    failed_tableaux["$tableau_key"]=1
  done < <(
    "$PYTHON_EXECUTABLE" - "$result_dir" "$fail_file" "$target_yd" <<'PY'
import csv
import sys
from pathlib import Path

result_dir = Path(sys.argv[1])
fail_file = Path(sys.argv[2])
target_yd = ''.join(sys.argv[3].split())

seen = set()
if result_dir.is_dir():
    for path in result_dir.glob('*.csv'):
        if path.name.startswith('all_SYT_'):
            continue
        try:
            with path.open(newline='', encoding='utf-8') as handle:
                for row in csv.DictReader(handle):
                    yd = ''.join((row.get('YoungDiagram') or '').split())
                    if yd != target_yd:
                        continue
                    succeeded = (row.get('SucceededQ') or '').strip().lower()
                    if succeeded in {'true', '1', 'yes'}:
                        continue
                    tableau = ''.join((row.get('Tableau') or '').split())
                    if tableau and tableau not in seen:
                        seen.add(tableau)
                        print(tableau)
        except (OSError, csv.Error, UnicodeError):
            continue

if fail_file.is_file():
    with fail_file.open(encoding='utf-8') as handle:
        for raw_line in handle:
            line = raw_line.strip()
            if not line or line.startswith('#'):
                continue
            parts = line.split('\t')
            if not parts or parts[0] == 'Tableau':
                continue
            tableau = ''.join(parts[0].split())
            if not tableau:
                continue
            if len(parts) >= 2:
                yd = ''.join(parts[1].split())
                if yd.startswith('{') and yd != target_yd:
                    continue
            if tableau not in seen:
                seen.add(tableau)
                print(tableau)
PY
  )
}

merge_completed_results() {
  if "$PYTHON_EXECUTABLE" -m bae_bertini.results \
    "$JOB_RESULT_DIR" "$YD" "$AGGREGATE_RESULT_FILE" "$FAIL_RESULT_FILE"; then
    return 0
  fi
  studio_event error 'Aggregate result merge failed. Inspect the calculation log; worker outputs are retained.'
  return 1
}

maybe_merge_completed_results() {
  if ((completed_since_merge >= RESULT_MERGE_EVERY || SECONDS - last_merge_seconds >= RESULT_MERGE_INTERVAL)); then
    if ! merge_completed_results; then
      failures=$((failures + 1))
    fi
    completed_since_merge=0
    last_merge_seconds=$SECONDS
  fi
}

studio_event() {
  [[ -n "${BAE_STUDIO_EVENTS_FILE:-}" ]] || return 0
  "$PYTHON_EXECUTABLE" -m bae_bertini.run_events "$@"
}

reap_completed_jobs() {
  local pid
  for pid in "${!worker_pids[@]}"; do
    if ! kill -0 "$pid" 2>/dev/null; then
      if ! wait "$pid"; then
        failures=$((failures + 1))
      fi
      unset 'worker_pids[$pid]'
      running_jobs=$((running_jobs - 1))
      completed_since_merge=$((completed_since_merge + 1))
    fi
  done
}

while (($#)); do
  case "$1" in
    --yd)
      [[ $# -ge 2 ]] || die "--yd needs an argument"
      YD="$2"
      shift 2
      ;;
    --list)
      [[ $# -ge 2 ]] || die "--list needs an argument"
      LIST_FILE="$2"
      shift 2
      ;;
    --output)
      [[ $# -ge 2 && -n "$2" ]] || die "--output needs an argument"
      OUTPUT_FILE="$2"
      shift 2
      ;;
    --part)
      [[ $# -ge 2 ]] || die "--part needs an argument"
      PART_INDEX="$2"
      shift 2
      ;;
    -n|--parts)
      [[ $# -ge 2 ]] || die "--parts needs an argument"
      PART_COUNT="$2"
      shift 2
      ;;
    -j|--jobs)
      [[ $# -ge 2 ]] || die "--jobs needs an argument"
      MAX_JOBS="$2"
      shift 2
      ;;
    --logs)
      [[ $# -ge 2 ]] || die "--logs needs an argument"
      LOG_DIR="$2"
      LOG_DIR_SET=1
      LOGS_ENABLED=1
      shift 2
      ;;
    --no-logs)
      LOGS_ENABLED=0
      shift
      ;;
    --rerun-existing)
      SKIP_EXISTING=0
      shift
      ;;
    --retry-failed)
      RETRY_FAILED=1
      shift
      ;;
    --cleanup-runs)
      CLEANUP_RUNS=1
      shift
      ;;
    --dry-run)
      DRY_RUN=1
      shift
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      die "unknown option: $1"
      ;;
  esac
done

[[ "$MAX_JOBS" =~ ^[1-9][0-9]*$ ]] || die "--jobs must be a positive integer"
[[ "$PART_COUNT" =~ ^[1-9][0-9]*$ ]] || die "--parts must be a positive integer"
[[ "$SYT_LOCK_STALE_SECONDS" =~ ^[1-9][0-9]*$ ]] || die "SYT_LOCK_STALE_SECONDS must be a positive integer"
[[ "$RESULT_MERGE_EVERY" =~ ^[1-9][0-9]*$ ]] || die "RESULT_MERGE_EVERY must be a positive integer"
[[ "$RESULT_MERGE_INTERVAL" =~ ^[1-9][0-9]*$ ]] || die "RESULT_MERGE_INTERVAL must be a positive integer"
[[ -f "$ROOT_DIR/src/bae_bertini/results.py" ]] || die "missing src/bae_bertini/results.py"
[[ -f "$RUN_SINGLE" ]] || die "missing $RUN_SINGLE"
command -v "$WOLFRAM_KERNEL" >/dev/null 2>&1 || die "Wolfram executable not found: $WOLFRAM_KERNEL"
command -v "$PYTHON_EXECUTABLE" >/dev/null 2>&1 || die "Python executable not found: $PYTHON_EXECUTABLE"
"$PYTHON_EXECUTABLE" -c 'import bertini' >/dev/null 2>&1 || die "Python cannot import bertini: $PYTHON_EXECUTABLE"

if ((CLEANUP_RUNS)); then
  export BERTINI_CLEANUP_RUNS=1
fi

if [[ -n "$YD" ]]; then
  parse_yd_partition_suffix "$YD"
fi

if [[ -n "$PART_INDEX" ]]; then
  [[ "$PART_INDEX" =~ ^[1-9][0-9]*$ ]] || die "--part must be a positive integer"
  PART_INDEX=$((10#$PART_INDEX))
  PART_COUNT=$((10#$PART_COUNT))
  ((PART_INDEX <= PART_COUNT)) || die "--part must be less than or equal to --parts"
fi

if [[ -z "$LIST_FILE" ]]; then
  [[ -n "$YD" ]] || die "pass either --yd or --list"
  yd_key="$(input_form_key "$YD")"
  LIST_FILE="$TABLEAUX_DIR/${yd_key}.txt"
  ensure_syt_list "$YD" "$LIST_FILE"
fi

[[ -f "$LIST_FILE" ]] || die "missing SYT list file: $LIST_FILE"

if [[ -z "$YD" ]]; then
  YD="$(resolve_yd_from_list "$LIST_FILE")"
fi

yd_key="$(input_form_key "$YD")"
AGGREGATE_RESULT_FILE="$(aggregate_result_file_for_yd "$YD")"
if [[ -n "$OUTPUT_FILE" ]]; then
  AGGREGATE_RESULT_FILE="$OUTPUT_FILE"
  if [[ "$AGGREGATE_RESULT_FILE" != /* ]]; then
    AGGREGATE_RESULT_FILE="$ROOT_DIR/$AGGREGATE_RESULT_FILE"
  fi
fi
FAIL_RESULT_FILE="$(fail_result_file_for_yd "$YD")"
JOB_RESULT_DIR="${BERTINI_BATCH_STAGE_DIR:-$RUNS_DIR/batch-results/$yd_key}"
if [[ "$JOB_RESULT_DIR" != /* ]]; then
  JOB_RESULT_DIR="$ROOT_DIR/$JOB_RESULT_DIR"
fi

if [[ -n "$PART_INDEX" && "$LOG_DIR_SET" -eq 0 ]]; then
  LOG_DIR="$LOGS_DIR/RunSingle/${yd_key}_part_${PART_INDEX}_of_${PART_COUNT}"
fi

mkdir -p "$RESULT_SYT_DIR"
mkdir -p "$JOB_RESULT_DIR"
if ((LOGS_ENABLED)); then
  mkdir -p "$LOG_DIR"
fi

if ((SKIP_EXISTING)); then
  load_completed_tableaux_map "$JOB_RESULT_DIR" "$AGGREGATE_RESULT_FILE" "$YD"
  load_failed_tableaux_map "$JOB_RESULT_DIR" "$FAIL_RESULT_FILE" "$YD"
fi

TOTAL_LIST_ENTRIES="$(count_syt_entries "$LIST_FILE")"
PART_START=1
PART_END="$TOTAL_LIST_ENTRIES"
PART_SIZE="$TOTAL_LIST_ENTRIES"

if [[ -n "$PART_INDEX" ]]; then
  base_size=$((TOTAL_LIST_ENTRIES / PART_COUNT))
  extra_count=$((TOTAL_LIST_ENTRIES % PART_COUNT))
  if ((PART_INDEX <= extra_count)); then
    PART_SIZE=$((base_size + 1))
    PART_START=$(((PART_INDEX - 1) * (base_size + 1) + 1))
  else
    PART_SIZE="$base_size"
    PART_START=$((extra_count * (base_size + 1) + (PART_INDEX - extra_count - 1) * base_size + 1))
  fi
  PART_END=$((PART_START + PART_SIZE - 1))
  if ((PART_SIZE == 0)); then
    PART_START=1
    PART_END=0
  fi
fi

if ((!DRY_RUN)); then
  studio_event plan "$LIST_FILE" "$PART_START" "$PART_END"
fi

printf 'Target YD: %s\n' "$YD"
printf 'SYT list: %s\n' "$LIST_FILE"
printf 'SYT entries in list: %d\n' "$TOTAL_LIST_ENTRIES"
if [[ -n "$PART_INDEX" ]]; then
  printf 'Partition: %d/%d entries %d-%d count %d\n' "$PART_INDEX" "$PART_COUNT" "$PART_START" "$PART_END" "$PART_SIZE"
fi
printf 'Aggregate result file: %s\n' "$AGGREGATE_RESULT_FILE"
printf 'Failure result file: %s\n' "$FAIL_RESULT_FILE"
printf 'Temporary batch results: %s\n' "$JOB_RESULT_DIR"
printf 'Bertini settings: lambda %s -> %s, working/default precision %s/%s\n' \
  "$BERTINI_INITIAL_LAMBDA" "$BERTINI_TARGET_LAMBDA" \
  "$BERTINI_WORKING_PRECISION" "$BERTINI_DEFAULT_PRECISION"
printf 'Bertini tracker: tolerance %s, infinity tolerance %s, max precision %s, max steps %s, max step size %s, max Newton iterations %s, predictor %s\n' \
  "$BERTINI_TRACKING_TOLERANCE" "$BERTINI_INFINITE_TOLERANCE" "$BERTINI_MAX_PRECISION" \
  "$BERTINI_MAX_NUM_STEPS" "$BERTINI_MAX_STEP_SIZE" \
  "$BERTINI_MAX_NEWTON_ITERATIONS" "$BERTINI_PREDICTOR"
printf 'Already solved SYTs: %d\n' "${#completed_tableaux[@]}"
printf 'Already failed SYTs: %d\n' "${#failed_tableaux[@]}"
printf 'Retry previously failed SYTs: %s\n' "$RETRY_FAILED"
if ((LOGS_ENABLED)); then
  printf 'Logs: %s\n' "$LOG_DIR"
else
  printf 'Logs: disabled\n'
fi
printf 'Cleanup successful run dirs: %s\n' "$CLEANUP_RUNS"

submitted=0
skipped=0
skipped_failed=0
failures=0
line_number=0
entry_number=0
outside_partition=0
completed_since_merge=0
last_merge_seconds=$SECONDS

declare -A scheduled_tableaux=()
declare -A worker_pids=()
running_jobs=0

while IFS= read -r syt || [[ -n "$syt" ]]; do
  line_number=$((line_number + 1))
  [[ -n "${syt//[[:space:]]/}" ]] || continue
  [[ "$syt" =~ ^[[:space:]]*# ]] && continue

  entry_number=$((entry_number + 1))
  if [[ -n "$PART_INDEX" ]] && ((entry_number < PART_START || entry_number > PART_END)); then
    outside_partition=$((outside_partition + 1))
    continue
  fi

  syt_key="$(input_form_key "$syt")"
  if ((SKIP_EXISTING)) && [[ -n "${completed_tableaux[$syt_key]+x}" ]]; then
    printf 'Skipping existing solved SYT in %s: %s\n' "$AGGREGATE_RESULT_FILE" "$syt"
    skipped=$((skipped + 1))
    if ((!DRY_RUN)); then studio_event skip "$entry_number" "$syt" 'Previously solved'; fi
    continue
  fi

  if ((SKIP_EXISTING && !RETRY_FAILED)) && [[ -n "${failed_tableaux[$syt_key]+x}" ]]; then
    printf 'Skipping existing failed SYT in %s: %s\n' "$FAIL_RESULT_FILE" "$syt"
    skipped=$((skipped + 1))
    skipped_failed=$((skipped_failed + 1))
    if ((!DRY_RUN)); then studio_event skip "$entry_number" "$syt" 'Previously failed'; fi
    continue
  fi

  if [[ -n "${scheduled_tableaux[$syt_key]+x}" ]]; then
    printf 'Skipping duplicate SYT entry on line %d: %s\n' "$line_number" "$syt"
    skipped=$((skipped + 1))
    if ((!DRY_RUN)); then studio_event skip "$entry_number" "$syt" 'Duplicate input entry'; fi
    continue
  fi
  scheduled_tableaux["$syt_key"]=1

  submitted=$((submitted + 1))
  job_id="$(printf '%05d' "$submitted")"
  stdout_log=""
  stderr_log=""
  if ((LOGS_ENABLED)); then
    stdout_log="$LOG_DIR/${job_id}.out"
    stderr_log="$LOG_DIR/${job_id}.err"
  fi

  cmd=(env "BERTINI_RESULT_SYT_DIR=$JOB_RESULT_DIR" "$WOLFRAM_KERNEL" -noprompt -script "$RUN_SINGLE" "$syt")
  if ((DRY_RUN)); then
    printf '[dry-run] '
    quote_cmd "${cmd[@]}"
    continue
  fi

  reap_completed_jobs
  while ((running_jobs >= MAX_JOBS)); do
    sleep .1
    reap_completed_jobs
  done

  printf 'Submitting job %s from line %d entry %d: %s\n' "$job_id" "$line_number" "$entry_number" "$syt"
  if [[ -n "${BAE_STUDIO_EVENTS_FILE:-}" ]]; then
    "$PYTHON_EXECUTABLE" -m bae_bertini.run_events worker "$entry_number" "$job_id" "$syt" \
      "$stdout_log" "$stderr_log" -- "${cmd[@]}" &
  elif ((LOGS_ENABLED)); then
    "${cmd[@]}" > "$stdout_log" 2> "$stderr_log" &
  else
    "${cmd[@]}" >/dev/null 2>&1 &
  fi
  worker_pids[$!]=1
  running_jobs=$((running_jobs + 1))
  # Refill the worker slot before periodically consolidating completed results.
  maybe_merge_completed_results
done < "$LIST_FILE"

if ((DRY_RUN)); then
  printf 'Dry run complete. Commands planned: %d, skipped existing: %d, skipped failed: %d\n' "$submitted" "$skipped" "$skipped_failed"
  if [[ -n "$PART_INDEX" ]]; then
    printf 'Outside selected partition: %d\n' "$outside_partition"
  fi
  exit 0
fi

while ((running_jobs > 0)); do
  reap_completed_jobs
  maybe_merge_completed_results
  if ((running_jobs > 0)); then sleep .1; fi
done

if ! merge_completed_results; then
  failures=$((failures + 1))
fi

printf 'Submitted: %d\n' "$submitted"
printf 'Skipped existing: %d\n' "$skipped"
printf 'Skipped failed: %d\n' "$skipped_failed"
if [[ -n "$PART_INDEX" ]]; then
  printf 'Outside selected partition: %d\n' "$outside_partition"
fi
printf 'Failed jobs: %d\n' "$failures"
if ((LOGS_ENABLED)); then
  printf 'Logs: %s\n' "$LOG_DIR"
else
  printf 'Logs: disabled\n'
fi
printf 'Aggregate result file: %s\n' "$AGGREGATE_RESULT_FILE"
printf 'Failure result file: %s\n' "$FAIL_RESULT_FILE"

if ((failures > 0)); then
  exit 1
fi
