/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.LocalRestriction
import Mathlib.Tactic.Ring

/-! # Partial pullbacks of the reverse Cauchy–Schwarz bound -/

public section

namespace FlaggedSkewSchur

open Matrix

/-- A nonnegative scalar times a partial pullback preserves the reverse
Cauchy–Schwarz bound. Coordinates with the same image are added. -/
theorem reverse_cauchy_schwarz_of_partial_pullback {ι κ : Type*} [Fintype ι] [Fintype κ]
    (H : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (f : κ → Option ι) (c : ℝ) (hc : 0 ≤ c)
    (hB : ∀ i j, B i j = c * ((f i).elim 0 (fun a ↦ (f j).elim 0 (fun b ↦ H a b))))
    (hH : ∀ x y, 0 < x ⬝ᵥ H *ᵥ x →
      (x ⬝ᵥ H *ᵥ x) * (y ⬝ᵥ H *ᵥ y) ≤ (x ⬝ᵥ H *ᵥ y) ^ 2)
    (x y : κ → ℝ) (hx : 0 < x ⬝ᵥ B *ᵥ x) :
    (x ⬝ᵥ B *ᵥ x) * (y ⬝ᵥ B *ᵥ y) ≤ (x ⬝ᵥ B *ᵥ y) ^ 2 := by
  classical
  let M : Matrix ι κ ℝ := Matrix.of fun a i ↦ (f i).elim 0 (fun b ↦ if b = a then 1 else 0)
  have hm (a : ι) (j : κ) : (H * M) a j = (f j).elim 0 (fun b ↦ H a b) := by
    cases hj : f j <;> simp [Matrix.mul_apply, M, hj, mul_ite]
  have hmat : B = c • (Mᵀ * (H * M)) := by
    apply Matrix.ext
    intro i j
    rw [hB, Matrix.smul_apply, smul_eq_mul]
    congr 1
    rw [Matrix.mul_apply]
    simp_rw [hm]
    cases hi : f i <;> simp [M, hi, ite_mul]
  have hform (u v : κ → ℝ) :
      u ⬝ᵥ B *ᵥ v = c * ((M *ᵥ u) ⬝ᵥ H *ᵥ (M *ᵥ v)) := by
    rw [hmat, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
  rw [hform] at hx
  have hp := pos_of_mul_pos_right hx hc
  rw [hform, hform, hform]
  calc
    _ = c ^ 2 *
        (((M *ᵥ x) ⬝ᵥ H *ᵥ (M *ᵥ x)) * ((M *ᵥ y) ⬝ᵥ H *ᵥ (M *ᵥ y))) := by ring
    _ ≤ c ^ 2 * ((M *ᵥ x) ⬝ᵥ H *ᵥ (M *ᵥ y)) ^ 2 :=
      mul_le_mul_of_nonneg_left (hH (M *ᵥ x) (M *ᵥ y) hp) (sq_nonneg c)
    _ = _ := by ring

end FlaggedSkewSchur
