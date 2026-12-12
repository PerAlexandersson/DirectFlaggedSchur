/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.SideForms
import DirectFlaggedSchur.MarkedSymm
import Mathlib.Tactic.Ring

/-! # Reassembling the three ranks of a cut -/

public section

namespace FlaggedSkewSchur

open Finset Matrix

variable {m w n : ℕ} {D : Finset (Cell m w)} {q : Factors m w} {γ : Fin (n + 1) → ℕ}

theorem onLeft_none (S : Finset (Cell m w)) (i : Request D (n + 1))
    (hi : leftRequest i = 0) : onLeft S i = none := by
  rcases i with a | p
  · have he : a = Fin.last n := by simpa [leftRequest] using hi
    simp [he, onLeft]
  · have he : p.val.1 = false := by simpa [leftRequest] using hi
    simp [onLeft, he]

theorem onRight_none (S : Finset (Cell m w)) (i : Request D (n + 1))
    (hi : leftRequest i = 1) : onRight S i = none := by
  rcases i with a | p
  · have he : a ≠ Fin.last n := by simpa [leftRequest] using hi
    simp [he, onRight]
  · have he : p.val.1 = true := by simpa [leftRequest] using hi
    simp [onRight, he]

theorem twice_symm (D : Finset (Cell m w)) (q : Factors m w) (γ : Fin n → ℕ)
    (i j : Option (Request D n)) : twice D q γ i j = twice D q γ j i := by
  cases i <;> cases j <;> try rfl
  exact congrArg (fun M : Matrix _ _ ℝ ↦ M _ _) (markedMatrix_isSymm D q γ).eq

theorem leftBlock_symm (t : ↥(cutRank D γ 2)) : (leftBlock q γ t).IsSymm :=
  IsSymm.ext fun _ _ ↦ congrArg (_ * ·) (twice_symm _ _ _ _ _)

theorem rightBlock_symm (s : ↥(cutRank D γ 0)) : (rightBlock q γ s).IsSymm :=
  IsSymm.ext fun _ _ ↦ twice_symm _ _ _ _ _

private theorem elim_zero {α : Type} (x : Option α) : x.elim (0 : ℝ) (fun _ ↦ 0) = 0 := by
  cases x <;> rfl

theorem cut_blocks_of_entries (hD : Skew D) (hn : 0 < n) (hq : Admissible D (n + 1) q)
    (hl : ∀ (t : ↥(cutRank D γ 2)) (i j : Request D (n + 1)), leftRequest i = 1 →
      leftRequest j = 1 → cutEntry q γ i j t.val = leftBlock q γ t i j)
    (hr : ∀ (s : ↥(cutRank D γ 0)) (i j : Request D (n + 1)), leftRequest i = 0 →
      leftRequest j = 0 → cutEntry q γ i j s.val = lowerMass q s * rightBlock q γ s i j)
    (hm : ∀ (s : ↥(cutRank D γ 1)) (i j : Request D (n + 1)), leftRequest i = 1 →
      leftRequest j = 0 → cutEntry q γ i j s.val = leftOnce q γ s.val i * rightOnce q γ s.val j) :
    markedMatrix D q γ = (∑ t : ↥(cutRank D γ 2), leftBlock q γ t) +
      (∑ i : ↥(cutRank D γ 1), middleBlock q γ i) +
      ∑ s : ↥(cutRank D γ 0), lowerMass q s • rightBlock q γ s := by
  classical
  have mixed (i j : Request D (n + 1)) (hi : leftRequest i = 1) (hj : leftRequest j = 0) :
      markedMatrix D q γ i j =
        ∑ s : ↥(cutRank D γ 1), leftOnce q γ s.val i * rightOnce q γ s.val j := by
    rw [markedMatrix_cutRank hD hn hq, hi, hj, add_zero, ← sum_coe_sort]
    exact sum_congr rfl fun s _ ↦ hm s i j hi hj
  ext i j
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hi := leftRequest_le_one i
  have hj := leftRequest_le_one j
  rcases (show leftRequest i = 0 ∨ leftRequest i = 1 by lia) with hi | hi <;>
    rcases (show leftRequest j = 0 ∨ leftRequest j = 1 by lia) with hj | hj
  · rw [markedMatrix_cutRank hD hn hq, hi, hj, add_zero, ← sum_coe_sort]
    simp only [leftBlock, middleBlock, Matrix.of_apply, Matrix.add_apply, vecMulVec_apply,
      leftOnce, onLeft_none _ _ hi, onLeft_none _ _ hj, once, twice, Option.elim_none,
      mul_zero, zero_mul, add_zero, sum_const_zero, zero_add]
    exact sum_congr rfl fun s _ ↦ hr s i j hi hj
  · rw [show markedMatrix D q γ i j = markedMatrix D q γ j i from
        congrArg (fun M : Matrix _ _ ℝ ↦ M j i) (markedMatrix_isSymm D q γ).eq,
      mixed j i hj hi]
    simp [leftBlock, rightBlock, middleBlock, vecMulVec_apply, leftOnce, rightOnce, twice,
      onLeft_none _ _ hi, onRight_none _ _ hj, once, elim_zero, mul_comm]
  · rw [mixed i j hi hj]
    simp [leftBlock, rightBlock, middleBlock, vecMulVec_apply, leftOnce, rightOnce, twice,
      onLeft_none _ _ hj, onRight_none _ _ hi, once, elim_zero]
  · rw [markedMatrix_cutRank hD hn hq, hi, hj, ← sum_coe_sort]
    simp only [Matrix.of_apply, Matrix.add_apply, rightBlock, middleBlock,
      vecMulVec_apply, rightOnce, twice, onRight_none _ _ hi,
      onRight_none _ _ hj, once, Option.elim_none, mul_zero, zero_mul, add_zero, sum_const_zero]
    exact sum_congr rfl fun t _ ↦ hl t i j hi hj

end FlaggedSkewSchur
