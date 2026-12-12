/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.QuadraticBound
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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
  have hin (i : ι) (hi : i = p ∨ i = q) : a i = 1 ∧ b i = H i i / 2 := by
    simp only [a, b, ite_eq_left hi, and_self]
  have hother (i : ι) (hi : ¬ (i = p ∨ i = q)) : a i = 0 ∧ b i = 1 := by
    simp only [a, b, ite_eq_right hi, and_self]
  have he : H = vecMulVec a b + vecMulVec b a := by
    apply Matrix.ext
    intro i j
    change H i j = a i * b j + b i * a j
    by_cases hi : i = p ∨ i = q
    · by_cases hj : j = p ∨ j = q
      · rw [(hin i hi).1, (hin j hj).1, one_mul, mul_one]
        by_cases hij : i = j
        · subst j
          rw [(hin i hi).2]
          ring
        have hsum : H i i + H j j = 2 := by
          rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
          · exact (hij rfl).elim
          · exact hdiag
          · rwa [add_comm]
          · exact (hij rfl).elim
        rw [hmeet i j hij (hi.elim Or.inl (Or.inr ∘ Or.inl)), (hin i hi).2, (hin j hj).2]
        linarith
      · have hij : i ≠ j := fun hij ↦ hj (hij ▸ hi)
        rw [(hin i hi).1, (hother j hj).1, (hother j hj).2, mul_zero, mul_one, add_zero]
        exact hmeet i j hij (hi.elim Or.inl (Or.inr ∘ Or.inl))
    · by_cases hj : j = p ∨ j = q
      · have hij : i ≠ j := fun hij ↦ hi (hij.symm ▸ hj)
        rw [(hother i hi).1, (hother i hi).2, (hin j hj).1, zero_mul, mul_one, zero_add]
        exact hmeet i j hij (Or.inr (Or.inr hj))
      · rw [(hother i hi).1, (hother j hj).1, zero_mul, mul_zero, zero_add]
        exact hout i j (fun h ↦ hi (Or.inl h)) (fun h ↦ hi (Or.inr h))
          (fun h ↦ hj (Or.inl h)) (fun h ↦ hj (Or.inr h))
  rw [he] at hx ⊢
  exact reverse_cauchy_schwarz_symmetrized a b x y hx

end FlaggedSkewSchur
