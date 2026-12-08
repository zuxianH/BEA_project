(* Data-only, job-scoped controls for newly started single-tableau kernels. *)

ClearAll[BertiniEffectiveStageTimeout];
BertiniEffectiveStageTimeout[configured_, stateDirectory_String, jobID_] := Module[
  {path, controls, minimum},
  If[! StringQ[jobID] || ! StringMatchQ[jobID, RegularExpression["[0-9]+"]],
    Return[configured]
  ];
  path = FileNameJoin[{stateDirectory, jobID <> ".json"}];
  If[! FileExistsQ[path], Return[configured]];
  controls = Quiet@Check[Import[path, "RawJSON"], $Failed];
  If[! AssociationQ[controls], Return[configured]];
  minimum = Lookup[controls, "minimum_stage_timeout_seconds", Missing["NotSet"]];
  If[! IntegerQ[minimum] || minimum <= 0, Return[configured]];
  Max[configured, minimum]
];
