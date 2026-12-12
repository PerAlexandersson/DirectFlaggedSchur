/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Marked

/-! # Symmetry and reindexing of marked matrices -/

public section

namespace FlaggedSkewSchur

open Finset Matrix

/-- The order of the two requests does not affect the weighted count. -/
theorem markedMatrix_isSymm {m w n : ℕ} (D : Finset (Cell m w)) (q : Factors m w)
    (γ : Fin n → ℕ) : (markedMatrix D q γ).IsSymm := by
  classical
  apply Matrix.IsSymm.ext
  intro i j
  change markedEntry D q γ j i = markedEntry D q γ i j
  rcases i with a | p <;> rcases j with b | r
  · change fillingSum D q (γ + extra b + extra a) = fillingSum D q (γ + extra a + extra b)
    rw [add_right_comm]
  · rfl
  · rfl
  · by_cases hp : p = r
    · subst r
      rfl
    have hr : r ≠ p := fun h ↦ hp h.symm
    by_cases hcell : p.val.2 = r.val.2
    · simp only [markedEntry, ite_eq_right hp, ite_eq_right hr,
        ite_eq_left hcell, ite_eq_left hcell.symm]
    have hcell' : r.val.2 ≠ p.val.2 := fun h ↦ hcell h.symm
    have he : (D.erase r.val.2).erase p.val.2 = (D.erase p.val.2).erase r.val.2 := by
      ext t
      simp only [mem_erase, and_left_comm]
    simp only [markedEntry, ite_eq_right hp, ite_eq_right hr,
      ite_eq_right hcell, ite_eq_right hcell']
    rw [he, mul_comm (markFactor n q r.val.1 r.val.2) (markFactor n q p.val.1 p.val.2)]

/-- Reindexing a matrix by an equivalence preserves the reverse
Cauchy–Schwarz inequality on vectors of positive quadratic value. -/
theorem reverse_cauchy_schwarz_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (H : Matrix κ κ ℝ) (e : ι ≃ κ)
    (hH : ∀ x y, 0 < x ⬝ᵥ H *ᵥ x →
      (x ⬝ᵥ H *ᵥ x) * (y ⬝ᵥ H *ᵥ y) ≤ (x ⬝ᵥ H *ᵥ y) ^ 2)
    (x y : ι → ℝ) (hx : 0 < x ⬝ᵥ H.submatrix e e *ᵥ x) :
    (x ⬝ᵥ H.submatrix e e *ᵥ x) * (y ⬝ᵥ H.submatrix e e *ᵥ y) ≤
      (x ⬝ᵥ H.submatrix e e *ᵥ y) ^ 2 := by
  have he (u v : ι → ℝ) :
      u ⬝ᵥ H.submatrix e e *ᵥ v = (u ∘ e.symm) ⬝ᵥ H *ᵥ (v ∘ e.symm) := by
    rw [Matrix.submatrix_mulVec_equiv]
    exact (comp_equiv_symm_dotProduct u _ e).symm
  simp only [he] at hx ⊢
  exact hH (x ∘ e.symm) (y ∘ e.symm) hx

end FlaggedSkewSchur
