/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.LocalBlock
public import DirectFlaggedSchur.SwitchExcess
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The square inequality on retained ranks

The matrices of incidence weights between consecutive ranks are `B` and `E`.
At fixed endpoints the switch permutes the middle rank, preserving the
product of the two incidence weights. The connectedness condition involves
only upper vertices joined through a common middle vertex.
-/

public section

namespace FlaggedSkewSchur

open Finset

variable {S M T : Type} [Fintype S] [Fintype M] [Fintype T]

omit [Fintype S] in
private theorem lower_potential (B : S → M → ℝ) (R g x : M → ℝ)
    (h : ∀ s, 0 < ∑ i, B s i * R i) :
    ∃ z : S → ℝ, ∀ s, ∑ i, B s i * (g i + R i * (z s - x i)) = 0 := by
  let z (s : S) := (∑ i, B s i * (R i * x i - g i)) / (∑ i, B s i * R i)
  refine ⟨z, fun s ↦ ?_⟩
  have he (i) : B s i * (g i + R i * (z s - x i)) =
      z s * (B s i * R i) - B s i * (R i * x i - g i) := by ring
  simp only [he, sum_sub_distrib, ← mul_sum]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ (h s).ne')

private theorem swap_weighted (E : M → T → ℝ) (r : T → ℝ) (f : M → ℝ) (a : M → T → ℝ) :
    ∑ t, r t * (2 * ∑ i, E i t * f i * a i t) =
      2 * ∑ i, f i * ∑ t, E i t * r t * a i t := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- The restricted square estimate with arbitrary positive endpoint masses.
The hypotheses on `A` and `D` are the orthogonal tests on the local quadratic forms. -/
theorem restricted_square [Nonempty T]
    (B : S → M → ℝ) (E : M → T → ℝ) (l : S → ℝ) (r : T → ℝ)
    (L R : M → ℝ) (τ : S → T → Equiv.Perm M)
    (hB : ∀ s i, 0 ≤ B s i) (hE : ∀ i t, 0 ≤ E i t)
    (hl : ∀ s, 0 < l s) (hr : ∀ t, 0 < r t)
    (hL : ∀ i, ∑ s, B s i * l s = L i) (hR : ∀ i, ∑ t, E i t * r t = R i)
    (hLp : ∀ i, 0 < L i) (hRp : ∀ i, 0 < R i)
    (hdown : ∀ s, 0 < ∑ i, B s i * R i) (hW : 0 < ∑ i, L i * R i)
    (hc : ∀ h : T → ℝ,
      (∀ i j k, 0 < E i j → 0 < E i k → h j = h k) → ∀ j k, h j = h k)
    (hp : ∀ s t i, B s (τ s t i) * E (τ s t i) t = B s i * E i t)
    (A : T → ℝ) (D : S → ℝ) (f g : M → ℝ)
    (hA : ∀ t, LocalBlock B (fun i ↦ E i t) l L f (fun s ↦ τ s t) (A t))
    (hD : ∀ s, LocalBlock (fun t i ↦ E i t) (B s) r R g (τ s) (D s)) :
    (∑ t, r t * A t) + 2 * (∑ i, f i * g i) + (∑ s, l s * D s) ≤
      (∑ i, (R i * f i + L i * g i)) ^ 2 / ∑ i, L i * R i := by
  let W := ∑ i, L i * R i
  let c := (∑ i, (R i * f i + L i * g i)) / W
  have hbal : c * W = ∑ i, (R i * f i + L i * g i) := div_mul_cancel₀ _ hW.ne'
  obtain ⟨x, y, hg, hy⟩ := switch_potential E L R r hE hLp hRp hr hR hc f g c hbal
  obtain ⟨z, hz⟩ := lower_potential B R g x hdown
  let a (i t) := y t - x i
  let b (s i) := z s - x i
  have ha (i) : ∑ t, E i t * r t * a i t = g i := hg i
  have hex := switch_excess B E l r τ hB hE hl hr hp a b (by intros; unfold a b; ring)
  simp only [ha] at hex
  have htop := sum_le_sum (s := univ) fun t _ ↦ mul_le_mul_of_nonneg_left
    ((hA t).shift hL (fun s i ↦ hp s t i) (fun i ↦ a i t) c (hy t)) (hr t).le
  have hbot := sum_le_sum (s := univ) fun s _ ↦ mul_le_mul_of_nonneg_left
    (hD s (b s) (hz s)) (hl s).le
  have hweight : (∑ t, r t * (c ^ 2 * ∑ i, E i t * L i)) = c ^ 2 * W := by
    simp only [mul_sum, W]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← hR i, mul_sum, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  have hfg := swap_weighted E r f a
  simp only [ha] at hfg
  have hgb := swap_weighted (fun i s ↦ B s i) l g (fun i s ↦ b s i)
  rw [hweight] at htop
  simp only [mul_add, sum_add_distrib, hfg] at htop
  simp only [mul_add, sum_add_distrib, mul_zero, sum_const_zero, hgb] at hbot
  rw [← hbal, mul_pow, show (∑ i, L i * R i) = W from rfl, mul_div_assoc,
    pow_two W, mul_div_cancel_right₀ _ (show W ≠ 0 from hW.ne')]
  simp only [mul_comm (E _ _) (B _ _)] at hbot
  linarith only [htop, hbot, hex]

end FlaggedSkewSchur
