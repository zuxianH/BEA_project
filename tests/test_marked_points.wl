(* Run with WolframKernel -noprompt -script tests/test_marked_points.wl *)
project = DirectoryName[DirectoryName[$InputFileName]];
Get[FileNameJoin[{project, "wolfram", "SUSYWBEWorkflow.wl"}]];
assert[condition_, label_] := If[! TrueQ[condition], Print["FAIL: ", label]; Exit[1]];
legacyChoice[yd_] := RandomSample[MinimalBy[Select[Endpoints[yd], #[[1]] > #[[2]] &], Total], 1][[1]];
shapes = {{3, 1}, {7, 4, 3, 2, 1}, {8, 4, 3, 2, 1}, {9, 4, 3, 2, 1}};
replacementCount = 0;
Do[
  legacy = BlockRandom[SeedRandom[seed]; {legacyChoice[shape], RandomInteger[10^9]}];
  unconfigured = BlockRandom[SeedRandom[seed]; {UseRandomMinimalMarkedPoint[shape], RandomInteger[10^9]}];
  configured = BlockRandom[SeedRandom[seed]; {UseRandomMinimalMarkedPoint[shape, {{4, 1}}, 18], RandomInteger[10^9]}];
  assert[unconfigured === legacy, "unset exclusions preserve selection and RNG state"];
  assert[Last[configured] === Last[legacy], "replacement preserves later random choices"];
  If[Total[shape] < 18,
    assert[configured === legacy, "smaller stages remain identical"],
    assert[First[configured] =!= {4, 1}, "large-stage exclusion is respected"];
    assert[MemberQ[MinimalBy[Select[Endpoints[shape], #[[1]] > #[[2]] &], Total], First[configured]],
      "replacement remains a minimal admissible coordinate choice"];
    If[First[legacy] === {4, 1}, replacementCount++]
  ],
  {shape, shapes}, {seed, 1, 30}
];
assert[replacementCount > 0, "test exercises the expensive marked-point branch"];
allExcluded = Quiet@Catch[
  UseRandomMinimalMarkedPoint[{9, 4, 3, 2, 1}, {{3, 2}, {4, 1}, {5, 0}}, 18],
  "BadBertiniOutput"
];
assert[allExcluded === $Failed, "invalid exclusion configuration fails explicitly"];
Print["All marked-point selection checks passed; replacements exercised: ", replacementCount];
Exit[0];
