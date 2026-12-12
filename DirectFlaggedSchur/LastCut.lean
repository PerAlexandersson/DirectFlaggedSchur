/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Prefix
import DirectFlaggedSchur.LastEquiv
import DirectFlaggedSchur.LastFill
import DirectFlaggedSchur.LastContent
import DirectFlaggedSchur.LastWeight
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Weighted filling sums split at the last letter -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D : Finset (Cell m w)}

open Classical in
/-- Each cut contributes the smaller alphabet count times the product
of the cell factors on its prefix. Its complement must be a strip. -/
theorem fillingSum_last (hD : Skew D) (q : Factors m w) (γ : Fin (n + 1) → ℕ) :
    fillingSum D q γ = ∑ S ∈ D.powerset,
      if Prefix D S ∧ Strip (D \ S) ∧ (D \ S).card = γ (Fin.last n) then
        cutFactor n q S * fillingSum S q (γ ∘ Fin.castSucc) else 0 := by
  classical
  rw [fillingSum, ← Equiv.sum_comp (lastEquiv D n), Fintype.sum_sigma, ← sum_coe_sort D.powerset]
  apply sum_congr rfl
  intro S _
  have hs := mem_powerset.mp S.property
  simp only [lastEquiv_apply, semistandard_joinLast_iff hD hs, multiplicity_joinLast_iff hs,
    fillWeight_joinLast hs]
  split
  · rename_i h
    simp only [h.1, h.2.1, h.2.2, true_and, fillingSum, mul_sum, mul_ite, mul_zero]
  · rename_i h
    apply sum_eq_zero
    intro T _
    exact ite_eq_right (fun g ↦ h ⟨g.1.1, g.1.2.1, g.2.1⟩)

end FlaggedSkewSchur
