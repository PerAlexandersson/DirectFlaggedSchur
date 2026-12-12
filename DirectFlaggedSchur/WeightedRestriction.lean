/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.PartialPullback
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # Weighted restriction with a diagonal decrease -/

public section

namespace FlaggedSkewSchur

open Matrix Finset

/-- After restricting a form and rescaling coordinates, we can decrease
each diagonal entry independently. This is the correction for dominoes. -/
theorem reverse_cauchy_schwarz_of_weighted_restriction {ι κ : Type} [Fintype ι] [Fintype κ]
    (H : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (f : κ → Option ι) (c : ℝ) (d : κ → ℝ)
    (hc : 0 ≤ c) (hb : B.IsSymm)
    (hH : ∀ x y, 0 < x ⬝ᵥ H *ᵥ x →
      (x ⬝ᵥ H *ᵥ x) * (y ⬝ᵥ H *ᵥ y) ≤ (x ⬝ᵥ H *ᵥ y) ^ 2)
    (hoff : ∀ i j, i ≠ j → B i j =
      d i * (c * ((f i).elim 0 fun a ↦ (f j).elim 0 fun b ↦ H a b)) * d j)
    (hdi : ∀ i, B i i ≤ d i * (c * ((f i).elim 0 fun a ↦ (f i).elim 0 fun b ↦ H a b)) * d i) :
    ∀ x y, 0 < x ⬝ᵥ B *ᵥ x →
      (x ⬝ᵥ B *ᵥ x) * (y ⬝ᵥ B *ᵥ y) ≤ (x ⬝ᵥ B *ᵥ y) ^ 2 := by
  classical
  let P := Matrix.of fun i j ↦ c * ((f i).elim 0 fun a ↦ (f j).elim 0 fun b ↦ H a b)
  have hP := reverse_cauchy_schwarz_of_partial_pullback H P f c hc (fun _ _ ↦ rfl) hH
  let T : (κ → ℝ) →ₗ[ℝ] (κ → ℝ) := LinearMap.pi fun i ↦ d i • LinearMap.proj i
  apply reverse_cauchy_schwarz_of_dominated_pullback P B hb T hP
  intro z
  change z ⬝ᵥ B *ᵥ z ≤ (fun i ↦ d i * z i) ⬝ᵥ P *ᵥ (fun i ↦ d i * z i)
  simp only [dotProduct, mulVec, mul_sum]
  refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
  by_cases h : i = j
  · subst j
    calc
      _ = B i i * (z i * z i) := by ring
      _ ≤ d i * P i i * d i * (z i * z i) :=
        mul_le_mul_of_nonneg_right (hdi i) (mul_self_nonneg _)
      _ = _ := by ring
  · rw [show B i j = d i * P i j * d j from hoff i j h]
    exact le_of_eq (by ring)

end FlaggedSkewSchur
