(* Focused numerical tests; no tableau solve, Bertini process or result files. *)
Get[FileNameJoin[{DirectoryName[DirectoryName[$InputFileName]], "wolfram", "solver", "NumericalWBE_SUSY.m"}]];

checks = 0; failures = 0;
expect[label_, condition_] := (
  checks++;
  If[TrueQ[condition], Print["PASS: ", label], failures++; Print["FAIL: ", label]]
);

Block[{prec = 200, InterpEqnsUptd, sol, \[CapitalLambda]0 = 6000,
       $BertiniStartRefinementGuardDigits = 40, $BertiniStartRefinementMaxIterations = 200,
       $BertiniStartRefinementTimeout = 10, testX},
  InterpEqnsUptd[_] := {testX^2 - 2};
  sol[6000] = {testX -> N[7/5, 200]};
  MyFindRoot;
  expect["200-digit target with guard digits", Abs[(testX /. MYminsolrep) - N[Sqrt[2], 300]] < 10^-220];
  expect["original seed retained", sol[6000] === {testX -> N[7/5, 200]}];

  sol[6000] = {testX -> Sqrt[2]};
  MyFindRoot;
  expect["exact algebraic numeric seeds remain supported", Abs[(testX /. MYminsolrep) - N[Sqrt[2], 300]] < 10^-220];

  InterpEqnsUptd[_] := {Expand[(testX - 10^20)^2 - 2]};
  sol[6000] = {testX -> N[10^20 + 7/5, 200]};
  outcome = Catch[MyFindRoot; "success", "BadBertiniOutput", Function[{value, tag}, "failed"]];
  expect["guard digits handle cancellation in an expanded polynomial", outcome === "success"];
  If[outcome === "success",
    expect["cancelled polynomial solution retains 200 digits of absolute accuracy",
      Abs[(testX /. MYminsolrep) - N[10^20 + Sqrt[2], 300]] < 10^-200]
  ];

  InterpEqnsUptd[_] := {testX^2 - 2};
  sol[6000] = {testX -> 10};
  $BertiniStartRefinementMaxIterations = 1;
  outcome = Quiet@Catch[MyFindRoot; "unexpected success", "BadBertiniOutput", Function[{value, tag}, "failed"]];
  expect["iteration exhaustion rejects an inaccurate start", outcome === "failed" && MYminsolrep === $Failed];

  $BertiniStartRefinementMaxIterations = 200;
  sol[6000] = {testX -> Indeterminate};
  outcome = Quiet@Catch[MyFindRoot; "unexpected success", "BadBertiniOutput", Function[{value, tag}, "failed"]];
  expect["nonfinite initial seed is rejected", outcome === "failed" && MYminsolrep === $Failed];

  Clear[testSlow];
  testSlow[x_?NumericQ] := (Pause[1]; x^2 - 2);
  InterpEqnsUptd[_] := {testSlow[testX]};
  sol[6000] = {testX -> N[7/5, 200]};
  $BertiniStartRefinementTimeout = 1/20;
  elapsed = First@AbsoluteTiming[
    outcome = Quiet@Catch[MyFindRoot; "unexpected success", "BadBertiniOutput", Function[{value, tag}, "failed"]]
  ];
  expect["refinement wall-time limit fails through the existing solver tag", outcome === "failed" && MYminsolrep === $Failed];
  expect["bounded failure returns promptly", elapsed < 3];
];

Print["Checks: ", checks, "; failures: ", failures];
Exit[If[failures == 0, 0, 1]];
