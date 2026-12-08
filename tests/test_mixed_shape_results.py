"""Shared result files must preserve older shapes when a new shape is merged."""

import csv
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from bae_bertini import results


class MixedShapeMergeTests(unittest.TestCase):
    def row(self, tableau, shape, success="true"):
        return dict(RunID=tableau, Tableau=tableau, YoungDiagram=shape,
                    SucceededQ=success, FailureReason="None" if success == "true" else "failed",
                    TimingSeconds="1", BetheRoots="{{1.2345678901234567890123456789}}")

    def test_new_shape_preserves_old_rows_and_limits_failure_report(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            stage = root / "staged"
            stage.mkdir()
            aggregate, failures = root / "aggregate.csv", root / "fail-new.txt"
            old = [self.row("{{1,2},{3}}", "{2,1}"),
                   self.row("{{1,3},{2}}", "{2,1}", "false")]
            new = [self.row("{{1,2,3},{4}}", "{3,1}"),
                   self.row("{{1,2,4},{3}}", "{3,1}", "false")]
            results.write_table(aggregate, results.FIELDS, old)
            snapshot = stage / "new.csv"
            results.write_table(snapshot, results.FIELDS, new)

            self.assertTrue(results.merge_results(stage, "{3,1}", aggregate, failures))
            with aggregate.open(newline="") as stream:
                actual = {row["Tableau"]: row for row in csv.DictReader(stream)}
            self.assertEqual(actual, {row["Tableau"]: row for row in old + new})
            with failures.open(newline="") as stream:
                failed = list(csv.DictReader(stream, delimiter="\t"))
            self.assertEqual([row["Tableau"] for row in failed], [new[1]["Tableau"]])
            self.assertFalse(snapshot.exists())

    def test_wrong_shape_snapshot_is_retained(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            stage = root / "staged"
            stage.mkdir()
            aggregate, failures = root / "aggregate.csv", root / "fail-new.txt"
            old = self.row("{{1,2},{3}}", "{2,1}")
            results.write_table(aggregate, results.FIELDS, [old])
            before = aggregate.read_bytes()
            wrong = stage / "wrong.csv"
            results.write_table(wrong, results.FIELDS, [old])

            self.assertFalse(results.merge_results(stage, "{3,1}", aggregate, failures))
            self.assertEqual(aggregate.read_bytes(), before)
            self.assertTrue(wrong.exists())


if __name__ == "__main__":
    unittest.main()
