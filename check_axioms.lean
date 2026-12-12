import DirectFlaggedSchur
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``FlaggedSkewSchur.strip_capacity, ``FlaggedSkewSchur.flagged_coeffs_nonneg,
      ``FlaggedSkewSchur.normalization_of_direct_slices] do
    let axioms ← collectAxioms decl
    let unexpected := axioms.filter fun a => !(allowed.contains a)
    unless unexpected.isEmpty do
      throwError "Unexpected axioms in {decl} {unexpected}"
    logInfo m!"{decl} uses {axioms}"
