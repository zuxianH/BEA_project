root = DirectoryName[DirectoryName[$InputFileName]];
SetEnvironment["BERTINI_SKIP_SUBSYT_ROOTS" -> "true"];
$BertiniRunSingleSYTOverride = {{1, 4, 6, 7, 8}, {2, 5}, {3}};
Get[FileNameJoin[{root, "wolfram", "RunSingle.wl"}]];
If[! TrueQ[result["SucceededQ"]] || subSYTResult =!= {},
  Print["FAIL: final result or intermediate-root opt-out"];
  Exit[1]
];
Print["PASS: native eight-box solve and intermediate-root opt-out"];
Exit[0];
