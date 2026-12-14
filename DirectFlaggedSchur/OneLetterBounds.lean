/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.QuadraticBound
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Matrix inequalities for the one-letter case -/

public section

namespace FlaggedSkewSchur

open Matrix

variable {ι : Type*} [Fintype ι]

private theorem dotProduct_outer (a b z : ι → ℝ) :
    z ⬝ᵥ vecMulVec a b *ᵥ z = (z ⬝ᵥ a) * (b ⬝ᵥ z) := by
  rw [dotProduct_mulVec, vecMul_vecMulVec, smul_dotProduct, smul_eq_mul]

/-- Subtracting a sum of indicator blocks from the all-ones matrix preserves the
reverse Cauchy–Schwarz bound. More generally, each block can be any square outer
product, and the initial matrix can also be a square outer product. -/
theorem reverse_cauchy_schwarz_sub_outer_products {κ : Type*} [Fintype κ]
    (a : ι → ℝ) (b : κ → ι → ℝ) (x y : ι → ℝ)
    (hx : 0 < x ⬝ᵥ (vecMulVec a a - ∑ k, vecMulVec (b k) (b k)) *ᵥ x) :
    (x ⬝ᵥ (vecMulVec a a - ∑ k, vecMulVec (b k) (b k)) *ᵥ x) *
      (y ⬝ᵥ (vecMulVec a a - ∑ k, vecMulVec (b k) (b k)) *ᵥ y) ≤
      (x ⬝ᵥ (vecMulVec a a - ∑ k, vecMulVec (b k) (b k)) *ᵥ y) ^ 2 := by
  refine reverse_cauchy_schwarz_of_nonpos_on_ker _
    ?_ (dotProductBilin ℝ ℝ a) ?_ x y hx
  · simp only [Matrix.IsSymm, transpose_sub, transpose_sum, transpose_vecMulVec]
  · intro z hz
    change a ⬝ᵥ z = 0 at hz
    simp only [sub_mulVec, dotProduct_sub, sum_mulVec, dotProduct_sum, dotProduct_outer,
      hz, mul_zero, zero_sub]
    apply neg_nonpos.mpr
    exact Finset.sum_nonneg fun k _ ↦ by
      rw [dotProduct_comm z (b k)]
      exact mul_self_nonneg _

/-- A symmetrized product of two vectors satisfies the reverse Cauchy–Schwarz bound,
including the case where the two vectors agree. -/
theorem reverse_cauchy_schwarz_symmetrized (a b x y : ι → ℝ)
    (hx : 0 < x ⬝ᵥ (vecMulVec a b + vecMulVec b a) *ᵥ x) :
    (x ⬝ᵥ (vecMulVec a b + vecMulVec b a) *ᵥ x) *
      (y ⬝ᵥ (vecMulVec a b + vecMulVec b a) *ᵥ y) ≤
      (x ⬝ᵥ (vecMulVec a b + vecMulVec b a) *ᵥ y) ^ 2 := by
  refine reverse_cauchy_schwarz_of_nonpos_on_ker _
    ?_ (dotProductBilin ℝ ℝ a) ?_ x y hx
  · exact calc
      (vecMulVec a b + vecMulVec b a)ᵀ = vecMulVec b a + vecMulVec a b := by
        rw [transpose_add, transpose_vecMulVec, transpose_vecMulVec]
      _ = _ := add_comm _ _
  · intro z hz
    change a ⬝ᵥ z = 0 at hz
    have hza := (dotProduct_comm z a).trans hz
    simp only [add_mulVec, dotProduct_add, dotProduct_outer, hza, hz, zero_mul,
      mul_zero, zero_add, le_refl]

/-- When every nonzero entry meets one of two distinguished indices, the ones off
the diagonal and the diagonal sum determine a symmetrized outer product. -/
theorem reverse_cauchy_schwarz_two_special (H : Matrix ι ι ℝ) (p q : ι)
    (hdiag : H p p + H q q = 2)
    (hmeet : ∀ i j, i ≠ j → (i = p ∨ i = q ∨ j = p ∨ j = q) → H i j = 1)
    (hout : ∀ i j, i ≠ p → i ≠ q → j ≠ p → j ≠ q → H i j = 0)
    (x y : ι → ℝ) (hx : 0 < x ⬝ᵥ H *ᵥ x) :
    (x ⬝ᵥ H *ᵥ x) * (y ⬝ᵥ H *ᵥ y) ≤ (x ⬝ᵥ H *ᵥ y) ^ 2 := by
  classical
  let a (i : ι) : ℝ := if i = p ∨ i = q then 1 else 0
  let b (i : ι) : ℝ := if i = p ∨ i = q then H i i / 2 else 1
  have he : H = vecMulVec a b + vecMulVec b a := by
    ext i j
    simp only [Matrix.add_apply, vecMulVec_apply, a, b]
    -- Only the mixed entry on p,q needs the diagonal sum.
    split_ifs <;> grind
  rw [he] at hx ⊢
  exact reverse_cauchy_schwarz_symmetrized a b x y hx

end FlaggedSkewSchur
