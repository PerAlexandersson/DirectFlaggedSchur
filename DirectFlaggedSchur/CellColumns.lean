/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Retention
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Semistandard fillings give feasible column contents -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D : Finset (Cell m w)} {T : D → Fin n}

/-- Every semistandard filling places its content within the column capacities. -/
theorem Semistandard.fits (h : Semistandard T) :
    Fits (height D) (Finsupp.equivFunOnFinite.symm (multiplicity T)) := by
  let F (j : Fin w) : Finset D := univ.filter fun x ↦ x.val.2 = j
  let X (j : Fin w) : Finset (Fin n) := (F j).image T
  have hcell (x y : D) (hcol : x.val.2 = y.val.2) (he : T x = T y) : x = y := by
    refine Subtype.ext (Prod.ext ?_ hcol)
    rcases lt_trichotomy x.val.1 y.val.1 with hxy | hxy | hyx
    · exact False.elim (((h x y).2 hcol hxy).ne he)
    · exact hxy
    · exact False.elim (((h y x).2 hcol.symm hyx).ne he.symm)
  refine ⟨X, ?_, ?_⟩
  · intro j
    change ((F j).image T).card ≤ (D.filter fun x ↦ x.2 = j).card
    refine card_image_le.trans (card_le_card_of_injOn Subtype.val ?_
      Subtype.val_injective.injOn)
    intro x hx
    exact mem_filter.mpr ⟨x.property, (mem_filter.mp hx).2⟩
  · ext i
    change columnContent X i = multiplicity T i
    rw [columnContent_apply]
    calc
      _ = (univ.filter fun j ↦ i ∈ X j).card := Finset.sum_boole (R := ℕ) _ _
      _ = _ := by
        symm
        unfold multiplicity
        refine card_bij (fun x _ ↦ x.val.2) ?_ ?_ ?_
        · intro x hx
          refine mem_filter.mpr ⟨mem_univ _, mem_image.mpr ⟨x, ?_, (mem_filter.mp hx).2⟩⟩
          exact mem_filter.mpr ⟨mem_univ _, rfl⟩
        · intro x hx y hy hcol
          exact hcell x y hcol ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
        · intro j hj
          obtain ⟨x, hx, hTi⟩ := mem_image.mp (mem_filter.mp hj).2
          exact ⟨x, mem_filter.mpr ⟨mem_univ _, hTi⟩, (mem_filter.mp hx).2⟩

end FlaggedSkewSchur
