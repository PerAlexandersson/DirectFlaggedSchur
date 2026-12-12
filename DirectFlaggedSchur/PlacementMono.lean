/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Vacancy
import Mathlib.Tactic.Choose

/-! # Monotonicity of letter placements -/

public section

namespace FlaggedSkewSchur

open Finset

/-- Increasing the capacity and decreasing the multiplicities preserves feasibility. -/
theorem Fits.mono {J : Type} [Fintype J] {n : ℕ} {H H' : J → ℕ} {u v : Fin n →₀ ℕ}
    (h : Fits H u) (hh : H ≤ H') (hv : v ≤ u) : Fits H' v := by
  classical
  obtain ⟨X, hX, hu⟩ := h
  let A (i : Fin n) : Finset J := univ.filter fun j ↦ i ∈ X j
  have hA (i : Fin n) : (A i).card = u i := by
    rw [← hu, columnContent_apply, ← sum_filter]
    simp [A]
  have he (i : Fin n) : ∃ B ⊆ A i, B.card = v i := by
    apply exists_subset_card_eq
    rw [hA]
    exact hv i
  choose B hBA hB using he
  let Y (j : J) : Finset (Fin n) := univ.filter fun i ↦ j ∈ B i
  have hsub (j : J) : Y j ⊆ X j := by
    intro i hi
    exact (mem_filter.mp (hBA i (mem_filter.mp hi).2)).2
  refine ⟨Y, fun j ↦ ((card_le_card (hsub j)).trans (hX j)).trans (hh j), ?_⟩
  ext i
  rw [columnContent_apply, ← sum_filter]
  have hcol : univ.filter (fun j ↦ i ∈ Y j) = B i := by
    ext j
    simp [Y]
  rw [hcol]
  simpa using hB i

end FlaggedSkewSchur
