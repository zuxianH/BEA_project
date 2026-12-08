(* Run with WolframKernel -noprompt -script tests/test_failure_diagnostics.wl *)
project = DirectoryName[DirectoryName[$InputFileName]];
Off[FrontEndObject::notavail];
Get[FileNameJoin[{project, "wolfram", "SUSYWBEWorkflow.wl"}]];
assert[condition_, label_] := If[!TrueQ[condition], Print["FAIL: ", label]; Exit[1]];

(* Model the recorded failure: Catch returns Nothing after two completed stages.
   The sequence-setup record and an unfinished stage must not inflate the count. *)
failed = <|
  "Tableau" -> {{1, 3}, {2, 4}}, "SucceededQ" -> False,
  "FailureReason" -> "Solver returned no solution history",
  "SolutionHistory" -> Nothing,
  "WorkflowStageTimings" -> {
    <|"Stage" -> "BuildTableauSequence", "TotalStageSeconds" -> 0.01|>,
    <|"Stage" -> "Start", "TotalStageSeconds" -> 1.|>,
    <|"Stage" -> "Interim", "TotalStageSeconds" -> 2.|>,
    <|"Stage" -> "Interim"|>
  }
|>;
assert[CompletedSYTStageCount[failed] === 2, "completed timings survive discarded history"];
assert[StringContainsQ[BuildRunFailureDiagnostic[failed], "CompletedStages=2/3"],
  "failure diagnostic reports completed stages"];
summary = First[BuildWorkflowTimingRows[failed]];
assert[summary["CompletedStageCount"] === 2, "timing summary uses the same count"];
assert[CompletedSYTStageCount[<|"SolutionHistory" -> {a, b, c}|>] === 3,
  "legacy history remains supported"];
assert[CompletedSYTStageCount[<||>] === 0, "missing evidence reports zero"];
assert[BuildRunFailureDiagnostic[<|"SucceededQ" -> True|>] === "", "successful diagnostic remains empty"];
Print["All failure diagnostic checks passed."];
Exit[0];
