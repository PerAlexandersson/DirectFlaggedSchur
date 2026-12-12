/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.ColumnMap
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Image

/-! # Filling sums under column embeddings -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m v w n : ℕ}

/-- An increasing reindexing of the columns preserves the filling sum with
the factors pulled back to the original cells. -/
theorem fillingSum_colMap (e : Fin v ↪o Fin w) (S : Finset (Cell m v))
    (q : Factors m w) (γ : Fin n → ℕ) :
    fillingSum (S.map (colMap e)) q γ = fillingSum S (colFactors e q) γ := by
  classical
  let c := Finset.equivMap (colMap e) S
  let f := c.arrowCongr (Equiv.refl (Fin n))
  have hc (x : S) : (c x).val = (x.val.1, e x.val.2) := rfl
  have hf (T : S → Fin n) (x : S) : f T (c x) = T x := by
    change T (c.symm (c x)) = T x
    rw [c.symm_apply_apply]
  unfold fillingSum
  rw [← Equiv.sum_comp f]
  apply sum_congr rfl
  intro T _
  have hstd : Semistandard (f T) ↔ Semistandard T := by
    constructor
    · intro h x y
      simpa only [hc, hf, e.le_iff_le, e.injective.eq_iff] using h (c x) (c y)
    · intro h x y
      obtain ⟨x, rfl⟩ := c.surjective x
      obtain ⟨y, rfl⟩ := c.surjective y
      simpa only [hc, hf, e.le_iff_le, e.injective.eq_iff] using h x y
  have hm : multiplicity (f T) = multiplicity T := by
    funext i
    symm
    apply card_equiv c
    intro x
    simp only [mem_filter, mem_univ, true_and, hf]
  have hw : fillWeight q (f T) = fillWeight (colFactors e q) T := by
    unfold fillWeight
    rw [← Equiv.prod_comp c]
    apply prod_congr rfl
    intro x _
    rw [hf]
    rfl
  simp only [hstd, hm, hw]

end FlaggedSkewSchur
