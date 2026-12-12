/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.MultivariateStability.Lorentzian
import Mathlib.Tactic.Ring

/-! # The matrix criterion from a quadratic bound -/

public section

namespace FlaggedSkewSchur

open Matrix RealRooted.Lorentzian

/-- Nonpositivity on the kernel of one linear functional gives the reverse
Cauchy–Schwarz inequality for a symmetric form. -/
theorem reverse_cauchy_schwarz_of_nonpos_on_ker {ι : Type*} [Fintype ι]
    (H : Matrix ι ι ℝ) (hH : H.IsSymm) (L : (ι → ℝ) →ₗ[ℝ] ℝ)
    (hker : ∀ z, L z = 0 → z ⬝ᵥ H *ᵥ z ≤ 0)
    (x y : ι → ℝ) (hx : 0 < x ⬝ᵥ H *ᵥ x) :
    (x ⬝ᵥ H *ᵥ x) * (y ⬝ᵥ H *ᵥ y) ≤ (x ⬝ᵥ H *ᵥ y) ^ 2 := by
  let z := L y • x - L x • y
  have hz : L z = 0 := by
    simp only [z, map_sub, map_smul, smul_eq_mul]
    ring
  have hs : L x ≠ 0 := fun h ↦ (not_lt_of_ge (hker x h)) hx
  have hsym : y ⬝ᵥ H *ᵥ x = x ⬝ᵥ H *ᵥ y := by
    simpa only [hH.eq] using Matrix.dotProduct_transpose_mulVec H y x
  have hcomplete : (x ⬝ᵥ H *ᵥ x) * (z ⬝ᵥ H *ᵥ z) =
      ((x ⬝ᵥ H *ᵥ x) * L y - L x * (x ⬝ᵥ H *ᵥ y)) ^ 2 +
        (L x) ^ 2 * ((x ⬝ᵥ H *ᵥ x) * (y ⬝ᵥ H *ᵥ y) - (x ⬝ᵥ H *ᵥ y) ^ 2) := by
    simp only [z, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym]
    ring
  have hnon := mul_nonpos_of_nonneg_of_nonpos hx.le (hker z hz)
  rw [hcomplete] at hnon
  refine le_of_not_gt (fun h ↦ ?_)
  exact (not_lt_of_ge hnon) <|
    add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sq_pos_of_ne_zero hs) (sub_pos.mpr h))

/-- A symmetric matrix nonpositive on the kernel of one linear functional passes the
Lorentzian matrix criterion. -/
theorem hasAtMostOnePositiveEigenvalue_of_nonpos_on_ker {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsSymm) (L : (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (hker : ∀ z, L z = 0 → z ⬝ᵥ H *ᵥ z ≤ 0) : HasAtMostOnePositiveEigenvalue H :=
  reverse_cauchy_schwarz_of_nonpos_on_ker H hH L hker

/-- A bound of a symmetric quadratic form by the square of a linear functional divided
by a fixed scalar gives the Lorentzian matrix criterion. -/
theorem hasAtMostOnePositiveEigenvalue_of_quadratic_bound {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsSymm) (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) (W : ℝ)
    (hbound : ∀ z, z ⬝ᵥ H *ᵥ z ≤ (L z) ^ 2 / W) : HasAtMostOnePositiveEigenvalue H := by
  apply hasAtMostOnePositiveEigenvalue_of_nonpos_on_ker H hH L
  intro z hz
  simpa [hz] using hbound z

end FlaggedSkewSchur
