/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Marked

/-! # The single ordinary letter -/

public section

namespace FlaggedSkewSchur

variable {m w : ℕ}

open Classical in
/-- The sole one-letter filling contributes weight one precisely on a horizontal strip. -/
theorem fillingSum_single (D : Finset (Cell m w)) (q : Factors m w)
    (γ : Fin 1 → ℕ) (h : γ 0 = D.card) :
    fillingSum D q γ = if Strip D then (1 : ℝ) else 0 := by
  let T : D → Fin 1 := fun _ ↦ 0
  have hstrip : Semistandard T ↔ Strip D := by
    constructor
    · intro hT x hx y hy hc
      have hxy : ¬ x.1 < y.1 := fun hlt ↦ (lt_irrefl (0 : Fin 1))
        ((hT ⟨x, hx⟩ ⟨y, hy⟩).2 hc hlt)
      have hyx : ¬ y.1 < x.1 := fun hlt ↦ (lt_irrefl (0 : Fin 1))
        ((hT ⟨y, hy⟩ ⟨x, hx⟩).2 hc.symm hlt)
      exact Prod.ext (le_antisymm (le_of_not_gt hyx) (le_of_not_gt hxy)) hc
    · intro hs x y
      refine ⟨fun _ _ ↦ le_rfl, fun hc hlt ↦ ?_⟩
      exact (hlt.ne (congrArg Prod.fst (hs x.val x.property y.val y.property hc))).elim
  have hcontent : multiplicity T = γ := by
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simp [multiplicity, T, h]
  have hweight : fillWeight q T = 1 := by
    simp [fillWeight, T]
  rw [fillingSum, Finset.sum_eq_single T]
  · simp [hstrip, hcontent, hweight]
  · intro U _ hU
    exact (hU (Subsingleton.elim U T)).elim
  · intro hT
    exact (hT (Finset.mem_univ _)).elim

/-- There are no internal cuts for a single letter, so every mark has weight one. -/
theorem markFactor_single (q : Factors m w) (i : Bool) (x : Cell m w) :
    markFactor 1 q i x = 1 := by
  cases i <;> simp [markFactor]

end FlaggedSkewSchur
