import Verification.Challenge
import MonochromaticSubgraphs
import Lean.Util.CollectAxioms

open Lean Meta Elab Command

/-! Compare the proved types with the standalone challenge, unfolding definitions
as needed. Check the transitive axiom set of each proof. -/

run_cmd liftTermElabM do
  for result in [`theorem_1_4, `theorem_1_5, `theorem_1_7, `theorem_5_1,
      `normal_of_fourthMoment, `normal_iff_fourthMoment] do
    let actual := `MonochromaticSubgraphs ++ result
    let expected := `ColoringChallenge ++ result
    let .thmInfo proof ← getConstInfo actual
      | throwError "{actual} is not a theorem"
    unless ← withTransparency .all (isDefEq proof.type (mkConst expected)) do
      throwError "{actual} differs from the statement in Verification/Challenge.lean"
    for axiomName in ← collectAxioms actual do
      unless axiomName ∈ [`propext, `Classical.choice, `Quot.sound] do
        throwError "{actual} uses unapproved axiom {axiomName}"
    logInfo m!"{actual}: statement and axioms verified"
