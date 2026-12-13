/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.VertexLabels
import Mathlib.Tactic.Ring

/-! # The unnormalized switch excess -/

public section

namespace FlaggedSkewSchur

open Finset

variable {S M T : Type} [Fintype S] [Fintype M] [Fintype T]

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
  let w (s : S) (t : T) (i : M) := l s * r t * (B s i * E i t)
  have haa : (∑ t, r t * ∑ s, l s * ∑ i, B s i * E i t * (a i t * a (τ s t i) t)) =
      ∑ t, ∑ s, ∑ i, w s t i * (a i t * a (τ s t i) t) := by
    simp only [mul_sum]
    refine sum_congr rfl fun t _ ↦ sum_congr rfl fun s _ ↦ sum_congr rfl fun i _ ↦ ?_
    dsimp only [w]
    ring
  have hbb : (∑ s, l s * ∑ t, r t * ∑ i, B s i * E i t * (b s i * b s (τ s t i))) =
      ∑ t, ∑ s, ∑ i, w s t i * (b s i * b s (τ s t i)) := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun t _ ↦ sum_congr rfl fun s _ ↦ sum_congr rfl fun i _ ↦ ?_
    dsimp only [w]
    ring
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
  have hswap : (∑ t, ∑ s, ∑ i, w s t i * ((z - a i t) * (z - b s i))) =
      ∑ t, ∑ s, ∑ i, w s t i * ((z - a (τ s t i) t) * (z - b s (τ s t i))) := by
    refine sum_congr rfl fun t _ ↦ sum_congr rfl fun s _ ↦ ?_
    calc
      _ = ∑ i, w s t (τ s t i) * ((z - a (τ s t i) t) * (z - b s (τ s t i))) :=
        (Equiv.sum_comp (τ s t) (fun i ↦ w s t i * ((z - a i t) * (z - b s i)))).symm
      _ = _ := sum_congr rfl fun i _ ↦ by simp only [w, hp]
  have htwo : 2 * (∑ t, ∑ s, ∑ i, w s t i * ((z - a i t) * (z - b s i))) =
      (∑ t, ∑ s, ∑ i, w s t i * ((z - a i t) * (z - b s i))) +
      ∑ t, ∑ s, ∑ i, w s t i * ((z - a (τ s t i) t) * (z - b s (τ s t i))) := by
    rw [two_mul]
    exact congrArg (_ + ·) hswap
  rw [hab (fun _ _ ↦ z) (fun _ _ ↦ z), haa, hab (fun i t ↦ z - a i t)
    (fun s i ↦ z - b s i), hbb, htwo]
  simp only [← sum_add_distrib]
  refine sum_le_sum fun t _ ↦ sum_le_sum fun s _ ↦ sum_le_sum fun i _ ↦ ?_
  have hw : 0 ≤ w s t i := mul_nonneg (mul_nonneg (hl s).le (hr t).le)
    (mul_nonneg (hB s i) (hE i t))
  have he : a i t + b s (τ s t i) = a (τ s t i) t + b s i :=
    sub_eq_sub_iff_add_eq_add.mp (h s t i (τ s t i))
  calc
    _ ≤ w s t i * (z * z + (z - (a i t + b s (τ s t i))) ^ 2) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hw
    _ = w s t i * (z * z + (z - (a i t + b s (τ s t i))) *
        (z - (a (τ s t i) t + b s i))) := by rw [pow_two, ← he]
    _ = _ := by ring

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
