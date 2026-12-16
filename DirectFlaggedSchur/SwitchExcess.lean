/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.VertexLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The unnormalized switch excess -/

public section

namespace FlaggedSkewSchur

open Finset

variable {S M T : Type} [Fintype S] [Fintype M] [Fintype T]

/-- Follow the four arrows around a switched chain. The coordinate at the
head of each arrow is `z` minus the coordinate at its tail. -/
theorem switch_cycle (a b c d z : ℝ) (h : a + b + c + d = 2 * z) :
    a * (z - d) + b * (z - a) + c * (z - b) + d * (z - c) =
      z ^ 2 + (a + c - z) ^ 2 := by
  calc
    _ = 2 * z ^ 2 - (a + c) * (b + d) := by linarith only [congrArg (z * ·) h]
    _ = _ := by rw [show b + d = 2 * z - (a + c) by linarith only [h]]; ring

/-- The two columns of the table give the endpoint products. Complementing
the two rows gives the middle products. The diagonal sums need not agree yet. -/
theorem switch_table (a b c d z : ℝ) :
    a * c + b * d + (z - a) * (z - b) + (z - c) * (z - d) =
      z ^ 2 + (a + d - z) * (b + c - z) := by
  ring

/-- The four products come from the successive visits to the endpoints and
middle vertices. When the switch fixes a chain, both middle visits coincide. -/
theorem switch_walk (a b c d z : ℝ) (h : a - b = c - d) :
    a * c + (z - a) * (z - b) + b * d + (z - c) * (z - d) =
      z * z + (z - a - d) ^ 2 := by
  have hw := switch_table a b c d z
  rw [show b + c = a + d by linarith only [h]] at hw
  linarith only [hw]

/-- The switch gives an exact identity even for signed weights.
Only the two middle vertices of each switched chain need to agree on a − b. -/
theorem switch_identity (B : S → M → ℝ) (E : M → T → ℝ) (l : S → ℝ) (r : T → ℝ)
    (τ : S → T → Equiv.Perm M)
    (hp : ∀ s t i, B s (τ s t i) * E (τ s t i) t = B s i * E i t)
    (a : M → T → ℝ) (b : S → M → ℝ) (z : ℝ)
    (h : ∀ s t i, a i t - b s i = a (τ s t i) t - b s (τ s t i)) :
    (∑ i, (∑ t, E i t * r t * z) * (∑ s, B s i * l s * z)) +
      (∑ t, ∑ s, ∑ i, l s * r t * (B s i * E i t) * (z - a i t - b s (τ s t i)) ^ 2) =
      (∑ t, r t * ∑ s, l s * ∑ i, B s i * E i t * (a i t * a (τ s t i) t)) +
      2 * (∑ i, (∑ t, E i t * r t * (z - a i t)) * (∑ s, B s i * l s * (z - b s i))) +
      ∑ s, l s * ∑ t, r t * ∑ i, B s i * E i t * (b s i * b s (τ s t i)) := by
  let w (s : S) (t : T) (i : M) := l s * r t * (B s i * E i t)
  have hab (u : M → T → ℝ) (v : S → M → ℝ) :
      (∑ i, (∑ t, E i t * r t * u i t) * (∑ s, B s i * l s * v s i)) =
      ∑ t, ∑ s, ∑ i, w s t i * (u i t * v s i) := by
    simp_rw [sum_mul]
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    rw [sum_comm]
    refine sum_congr rfl fun s _ ↦ sum_congr rfl fun i _ ↦ ?_
    dsimp only [w]
    ring
  let F (s : S) (t : T) (i : M) := w s t i * ((z - a i t) * (z - b s i))
  have hswap : 2 * (∑ t, ∑ s, ∑ i, F s t i) =
      (∑ t, ∑ s, ∑ i, F s t i) + ∑ t, ∑ s, ∑ i, F s t (τ s t i) := by
    rw [two_mul]
    exact congrArg (_ + ·) (sum_congr rfl fun t _ ↦ sum_congr rfl fun s _ ↦
      (Equiv.sum_comp (τ s t) (F s t)).symm)
  rw [hab (fun _ _ ↦ z) (fun _ _ ↦ z), hab (fun i t ↦ z - a i t) (fun s i ↦ z - b s i), hswap]
  simp only [mul_sum]
  conv_rhs => rhs; rw [sum_comm]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun t _ ↦ sum_congr rfl fun s _ ↦ sum_congr rfl fun i _ ↦ ?_
  simp only [F, w, hp]
  rw [← mul_add, ← switch_walk _ _ _ _ _ (h s t i)]
  ring

/-- Edge coordinates at opposite ends sum to `z`. After switching one mixed term,
each chain contributes its weight times `z²` plus a nonnegative square. -/
theorem switch_split_excess (B : S → M → ℝ) (E : M → T → ℝ) (l : S → ℝ) (r : T → ℝ)
    (τ : S → T → Equiv.Perm M) (hB : ∀ s i, 0 ≤ B s i) (hE : ∀ i t, 0 ≤ E i t)
    (hl : ∀ s, 0 < l s) (hr : ∀ t, 0 < r t)
    (hp : ∀ s t i, B s (τ s t i) * E (τ s t i) t = B s i * E i t)
    (a : M → T → ℝ) (b : S → M → ℝ) (z : ℝ)
    (h : ∀ s t i j, a i t - b s i = a j t - b s j) :
    (∑ i, (∑ t, E i t * r t * z) * (∑ s, B s i * l s * z)) ≤
      (∑ t, r t * ∑ s, l s * ∑ i, B s i * E i t * (a i t * a (τ s t i) t)) +
      2 * (∑ i, (∑ t, E i t * r t * (z - a i t)) * (∑ s, B s i * l s * (z - b s i))) +
      ∑ s, l s * ∑ t, r t * ∑ i, B s i * E i t * (b s i * b s (τ s t i)) := by
  rw [← switch_identity B E l r τ hp a b z (fun s t i ↦ h s t i (τ s t i))]
  refine le_add_of_nonneg_right (sum_nonneg fun t _ ↦ sum_nonneg fun s _ ↦
    sum_nonneg fun i _ ↦ mul_nonneg ?_ (sq_nonneg _))
  exact mul_nonneg (mul_nonneg (hl s).le (hr t).le) (mul_nonneg (hB s i) (hE i t))

/-- A weight-preserving switch pairs the mixed terms so that the excess is a sum of squares. -/
theorem switch_excess (B : S → M → ℝ) (E : M → T → ℝ) (l : S → ℝ) (r : T → ℝ)
    (τ : S → T → Equiv.Perm M) (hB : ∀ s i, 0 ≤ B s i) (hE : ∀ i t, 0 ≤ E i t)
    (hl : ∀ s, 0 < l s) (hr : ∀ t, 0 < r t)
    (hp : ∀ s t i, B s (τ s t i) * E (τ s t i) t = B s i * E i t)
    (a : M → T → ℝ) (b : S → M → ℝ) (h : ∀ s t i j, a i t - b s i = a j t - b s j) :
    0 ≤ (∑ t, r t * ∑ s, l s * ∑ i, B s i * E i t * (a i t * a (τ s t i) t)) +
      2 * (∑ i, (∑ t, E i t * r t * a i t) * (∑ s, B s i * l s * b s i)) +
      ∑ s, l s * ∑ t, r t * ∑ i, B s i * E i t * (b s i * b s (τ s t i)) := by
  simpa [mul_neg, sum_neg_distrib] using switch_split_excess B E l r τ hB hE hl hr hp a b 0 h

end FlaggedSkewSchur
