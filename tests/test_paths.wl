(* Run from any working directory; checks canonical source and output paths. *)
project = DirectoryName[DirectoryName[$InputFileName]];
assert[condition_, label_] := If[! TrueQ[condition], Print["FAIL: ", label]; Exit[1]];
Get[FileNameJoin[{project, "wolfram", "SUSYWBEWorkflow.wl"}]];
assert[SUSYWBEProjectDirectory[] === project, "workflow finds project root"];
assert[SUSYWBESolverDirectory[] === FileNameJoin[{project, "wolfram", "solver"}], "canonical solver path"];
assert[SUSYWBEUtilsDirectory[] === FileNameJoin[{project, "wolfram", "utils"}], "canonical utility path"];
assert[DefaultResultSYTDirectory[] === FileNameJoin[{project, "workspace", "results"}], "generated result path"];

(* Temporary work roots must isolate workers and preserve explicit overrides. *)
originalWorkRoot = Environment["BERTINI_WORK_ROOT"];
scratchRoot = FileNameJoin[{$TemporaryDirectory, CreateUUID["bertini-paths-"]}];
SetEnvironment["BERTINI_WORK_ROOT" -> scratchRoot];
firstRun = BuildSYTRunEnvironment[];
secondRun = BuildSYTRunEnvironment[];
assert[firstRun["WorkDir"] === FileNameJoin[{scratchRoot, firstRun["RunID"]}], "temporary work root is used"];
assert[firstRun["WorkDir"] =!= secondRun["WorkDir"], "workers get unique work directories"];
assert[DirectoryQ[firstRun["SavedDataDir"]], "exchange directory exists in scratch"];
explicitWork = FileNameJoin[{scratchRoot, "explicit"}];
explicitRun = BuildSYTRunEnvironment[WorkDir -> explicitWork];
assert[explicitRun["WorkDir"] === explicitWork, "explicit work directory takes precedence"];
SetEnvironment["BERTINI_WORK_ROOT" -> ""];
defaultRun = BuildSYTRunEnvironment[];
assert[defaultRun["WorkDir"] === FileNameJoin[{project, "workspace", "runs", defaultRun["RunID"]}], "empty root retains project default"];
DeleteDirectory[defaultRun["WorkDir"], DeleteContents -> True];
DeleteDirectory[scratchRoot, DeleteContents -> True];
SetEnvironment["BERTINI_WORK_ROOT" -> If[StringQ[originalWorkRoot], originalWorkRoot, None]];

Get[FileNameJoin[{project, "wolfram", "checkDistances.wl"}]];
assert[$CheckDistancesDirectory === FileNameJoin[{project, "data", "references"}], "reference directory has no user-specific path"];
Print["All Wolfram path checks passed."];
Exit[0];
