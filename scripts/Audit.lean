import MoralObjectivity
import Lean

open Lean Lean.Elab.Command

-- Use the same transitive dependency walk as Lean 4.8's #print axioms.
run_cmd do
  let env ← getEnv
  let mut count := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`MoralObjectivity).isPrefixOf mod do continue
    for info in data.constants do
      let name := info.name
      if let .axiomInfo _ := info then
        throwError "Unexpected axiom {name} in {mod}"
      let .thmInfo _ := info | continue
      -- Exclude structure projections and compiler-generated helper lemmas.
      if env.isProjectionFn name then continue
      unless (← findDeclarationRanges? name).isSome do continue
      let (_, state) := ((CollectAxioms.collect name).run env).run {}
      unless state.axioms.isEmpty do
        throwError "{name} depends on {state.axioms.toList}"
      count := count + 1
  if count == 0 then throwError "No project theorems found"
  logInfo m!"Checked {count} theorems without axiom dependencies."
