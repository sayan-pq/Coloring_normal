import MonochromaticSubgraphs
import Lean.Util.Sorry

open Lean Elab Command

/-! Inspect the compiled declarations of the proof module, including private lemmas. -/

run_cmd do
  let env ← getEnv
  let some moduleIdx := env.getModuleIdx? `MonochromaticSubgraphs
    | throwError "MonochromaticSubgraphs was not imported"
  let mut checked := 0
  for (name, info) in env.constants.toList do
    if env.getModuleIdxFor? name == some moduleIdx then
      checked := checked + 1
      if let .axiomInfo axiomInfo := info then
        -- Lean 4.19 exports unsafe compiler specializations as axiom entries.
        unless axiomInfo.isUnsafe do
          throwError "Unexpected axiom: {name}"
      if info.type.hasSorry || (info.value? (allowOpaque := true)).any Expr.hasSorry then
        throwError "Proof placeholder in {name}"
  if checked == 0 then
    throwError "No declarations audited"
  logInfo m!"Audited {checked} declarations for safe local axioms and proof placeholders"
