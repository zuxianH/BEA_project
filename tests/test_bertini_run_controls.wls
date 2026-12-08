(* Run with WolframKernel -noprompt -script tests/test_bertini_run_controls.wls. *)
Get[FileNameJoin[{DirectoryName[DirectoryName[$InputFileName]], "wolfram", "BertiniRunControls.wl"}]];

directory = CreateDirectory[FileNameJoin[{$TemporaryDirectory, "bertini-controls-" <> CreateUUID[]}]];
path = FileNameJoin[{directory, "123456.json"}];
checks = 0;
failures = 0;
expect[label_, actual_, expected_] := (
  checks++;
  If[SameQ[actual, expected],
    Print["PASS: ", label],
    failures++; Print["FAIL: ", label, " expected ", expected, " got ", actual]
  ]
);
writeControl[value_] := Export[path, <|"minimum_stage_timeout_seconds" -> value|>, "RawJSON"];
effective[configured_: 3600, jobID_: "123456"] := BertiniEffectiveStageTimeout[configured, directory, jobID];

expect["missing control retains configured timeout", effective[], 3600];
writeControl[10800];
expect["valid job-scoped control raises timeout", effective[], 10800];
expect["another job cannot use this control", effective[3600, "123457"], 3600];
expect["non-numeric job ID is rejected", effective[3600, "../123456"], 3600];
expect["absent job ID is rejected", effective[3600, ""], 3600];
expect["numeric value is not a job-ID string", effective[3600, 123456], 3600];
expect["control never lowers configured timeout", effective[14400], 14400];
writeControl[1200];
expect["smaller override retains configured timeout", effective[], 3600];
Do[
  writeControl[value];
  expect["invalid timeout " <> ToString[value, InputForm], effective[], 3600],
  {value, {0, -1, 1.5, "10800", "Run[\"do-not-evaluate\"]", Null, True}}
];
Export[path, <|"other_key" -> 10800|>, "RawJSON"];
expect["missing timeout key retains configured timeout", effective[], 3600];
Export[path, {10800}, "RawJSON"];
expect["non-object JSON retains configured timeout", effective[], 3600];
Export[path, "{malformed", "String"];
expect["malformed JSON retains configured timeout", effective[], 3600];

DeleteDirectory[directory, DeleteContents -> True];
Print["Checks: ", checks, "; failures: ", failures];
Exit[If[failures == 0, 0, 1]];
