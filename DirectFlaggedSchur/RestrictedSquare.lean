/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.LocalBlock
public import DirectFlaggedSchur.SwitchExcess
public import DirectFlaggedSchur.CutLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The square inequality on retained ranks

The matrices of incidence weights between consecutive ranks are `B` and `E`.
At fixed endpoints the switch permutes the middle rank, preserving the
product of the two incidence weights. We solve for all the vertex labels at once.
Connectivity of the top rank through middle vertices suffices in the application.
-/

public section

namespace FlaggedSkewSchur

open Finset

variable {S M T : Type} [Fintype S] [Fintype M] [Fintype T]

private theorem swap_weighted (E : M → T → ℝ) (r : T → ℝ) (f : M → ℝ) (a : M → T → ℝ) :
    ∑ t, r t * (2 * ∑ i, E i t * f i * a i t) =
      2 * ∑ i, f i * ∑ t, E i t * r t * a i t := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

private theorem middle_nonpos {L R F G : ℝ} (hL : 0 < L) (hR : 0 < R)
    (h : R * F + L * G = 0) : F * G ≤ 0 := by
  apply nonpos_of_mul_nonpos_right _ hR
  linarith only [congrArg (· * G) h, mul_nonneg hL.le (sq_nonneg G)]

section
variable [Nonempty M]
    (B : S → M → ℝ) (E : M → T → ℝ) (l : S → ℝ) (r : T → ℝ)
    (L R : M → ℝ) (τ : S → T → Equiv.Perm M)
    (hB : ∀ s i, 0 ≤ B s i) (hE : ∀ i t, 0 ≤ E i t)
    (hl : ∀ s, 0 < l s) (hr : ∀ t, 0 < r t)
    (hL : ∀ i, ∑ s, B s i * l s = L i) (hR : ∀ i, ∑ t, E i t * r t = R i)
    (hLp : ∀ i, 0 < L i) (hRp : ∀ i, 0 < R i)
    (hc : CutConnected B E)
    (hp : ∀ s t i, B s (τ s t i) * E (τ s t i) t = B s i * E i t)
    (A : T → ℝ) (D : S → ℝ) (f g : M → ℝ)
    (hA : ∀ t, LocalBlock B (fun i ↦ E i t) l L f (fun s ↦ τ s t) (A t))
    (hD : ∀ s, LocalBlock (fun t i ↦ E i t) (B s) r R g (τ s) (D s))
include hL hR hp

omit [Nonempty M] in
/-- The sum of the three ranks of local forms equals the global quadratic
plus the switch squares. This identity holds before we balance the slopes. -/
theorem cut_expansion (a : M → T → ℝ) (b : S → M → ℝ) (z : ℝ)
    (h : ∀ s t i, a i t - b s i = a (τ s t i) t - b s (τ s t i)) :
    (∑ t, r t * A t) + 2 * (∑ i, f i * g i) + (∑ s, l s * D s) +
      2 * z * (∑ i, (R i * f i + L i * g i)) + z ^ 2 * (∑ i, L i * R i) +
      (∑ t, ∑ s, ∑ i, l s * r t * (B s i * E i t) * (z - a i t - b s (τ s t i)) ^ 2) =
    (∑ t, r t * (A t + 2 * (∑ i, E i t * f i * a i t) +
      ∑ s, l s * ∑ i, B s i * E i t * (a i t * a (τ s t i) t))) +
    (∑ s, l s * (D s + 2 * (∑ i, B s i * g i * b s i) +
      ∑ t, r t * ∑ i, E i t * B s i * (b s i * b s (τ s t i)))) +
    2 * ∑ i, (f i + L i * z - ∑ s, B s i * l s * b s i) *
      (g i + R i * z - ∑ t, E i t * r t * a i t) := by
  let U (i) := ∑ s, B s i * l s * b s i
  let V (i) := ∑ t, E i t * r t * a i t
  have mid (i) : (f i + L i * z - U i) * (g i + R i * z - V i) =
      f i * g i + z * (R i * f i + L i * g i) - f i * V i - g i * U i +
        (R i * z - V i) * (L i * z - U i) := by ring
  have hmid := sum_congr (s₁ := univ) rfl (fun i _ ↦ mid i)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at hmid
  have hex := switch_identity B E l r τ hp a b z h
  have ha (i) : ∑ t, E i t * r t * (z - a i t) = R i * z - V i := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hR, V]
  have hb (i) : ∑ s, B s i * l s * (z - b s i) = L i * z - U i := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hL, U]
  have mass (i) : R i * z * (L i * z) = z ^ 2 * (L i * R i) := by ring
  simp only [ha, hb, ← sum_mul, hL, hR, mass, ← mul_sum] at hex
  have hf := swap_weighted E r f a
  have hg := swap_weighted (fun i s ↦ B s i) l g (fun i s ↦ b s i)
  simp only [mul_add, sum_add_distrib, mul_comm (E _ _) (B _ _)]
  linarith only [hf, hg, hmid, hex]

include hl hr hLp hRp hA hD

omit [Nonempty M] in
/-- For any solution of the local equations we can keep all the switch squares.
Connectivity is needed only to find a solution. -/
theorem cut_remainder (a : M → T → ℝ) (b : S → M → ℝ) (z : ℝ)
    (h : ∀ s t i, a i t - b s i = a (τ s t i) t - b s (τ s t i))
    (hy : ∀ t, ∑ i, E i t * (f i + L i * a i t) = 0)
    (hv : ∀ s, ∑ i, B s i * (g i + R i * b s i) = 0)
    (hx : ∀ i, R i * (f i + L i * z - ∑ s, B s i * l s * b s i) +
      L i * (g i + R i * z - ∑ t, E i t * r t * a i t) = 0) :
    (∑ t, r t * A t) + 2 * (∑ i, f i * g i) + (∑ s, l s * D s) +
      2 * z * (∑ i, (R i * f i + L i * g i)) + z ^ 2 * (∑ i, L i * R i) +
      (∑ t, ∑ s, ∑ i, l s * r t * (B s i * E i t) * (z - a i t - b s (τ s t i)) ^ 2) ≤ 0 := by
  rw [cut_expansion B E l r L R τ hL hR hp A D f g a b z h]
  refine add_nonpos (add_nonpos ?_ ?_) (mul_nonpos_of_nonneg_of_nonpos zero_le_two ?_)
  · exact sum_nonpos fun t _ ↦ mul_nonpos_of_nonneg_of_nonpos (hr t).le
      (hA t (fun i ↦ a i t) (hy t))
  · exact sum_nonpos fun s _ ↦ mul_nonpos_of_nonneg_of_nonpos (hl s).le (hD s (b s) (hv s))
  · exact sum_nonpos fun i _ ↦ middle_nonpos (hLp i) (hRp i) (hx i)

include hB hE hc

/-- The extended form is nonpositive on the hyperplane C + zW = 0.
Fix the minimizing coordinate first, then balance the local slopes. -/
theorem vertex_minimum :
    ∃ z : ℝ, (∑ i, (R i * f i + L i * g i)) + z * (∑ i, L i * R i) = 0 ∧
      (∑ t, r t * A t) + 2 * (∑ i, f i * g i) + (∑ s, l s * D s) +
      2 * z * (∑ i, (R i * f i + L i * g i)) + z ^ 2 * (∑ i, L i * R i) ≤ 0 := by
  let z := -(∑ i, (R i * f i + L i * g i)) / ∑ i, L i * R i
  have hw : 0 < ∑ i, L i * R i :=
    sum_pos (fun i _ ↦ mul_pos (hLp i) (hRp i)) univ_nonempty
  have hz : (∑ i, (R i * f i + L i * g i)) + z * (∑ i, L i * R i) = 0 := by
    unfold z
    rw [div_mul_cancel₀ _ hw.ne', add_neg_cancel]
  obtain ⟨x, y, v, hy, hv, hx⟩ :=
    cut_labels_at B E l r L R hB hE hl hr hLp hRp hc f g hL hR z hz
  let a (i t) := y t - x i
  let b (s i) := v s - x i
  refine ⟨z, hz, ?_⟩
  have bound := cut_remainder B E l r L R τ hl hr hL hR hLp hRp hp A D f g hA hD a b z
    (by intros; unfold a b; ring) hy hv hx
  refine le_trans (le_add_of_nonneg_right ?_) bound
  refine sum_nonneg fun t _ ↦ sum_nonneg fun s _ ↦ sum_nonneg fun i _ ↦ mul_nonneg ?_ (sq_nonneg _)
  exact mul_nonneg (mul_nonneg (hl s).le (hr t).le) (mul_nonneg (hB s i) (hE i t))

/-- For each input to the local forms we can choose the extra coordinate
so that the extended quadratic form is nonpositive. -/
theorem vertex_nonpos :
    ∃ z : ℝ, (∑ t, r t * A t) + 2 * (∑ i, f i * g i) + (∑ s, l s * D s) +
      2 * z * (∑ i, (R i * f i + L i * g i)) + z ^ 2 * (∑ i, L i * R i) ≤ 0 := by
  obtain ⟨z, _, h⟩ := vertex_minimum B E l r L R τ hB hE hl hr hL hR hLp hRp hc hp A D f g hA hD
  exact ⟨z, h⟩

end

/-- Completing the square gives a single linear functional controlling the
extended form on the entire space, including the extra coordinate. -/
theorem extended_square {Q C W : ℝ} (hw : 0 < W)
    (h : ∃ z : ℝ, Q + 2 * z * C + z ^ 2 * W ≤ 0) (u : ℝ) :
    Q + 2 * u * C + u ^ 2 * W ≤ (C + u * W) ^ 2 / W := by
  obtain ⟨z, hz⟩ := h
  rw [le_div_iff₀ hw]
  linarith only [mul_nonpos_of_nonneg_of_nonpos hw.le hz, sq_nonneg (C + z * W)]

private theorem endpoint_square {l x A : ℝ} (hl : 0 < l)
    (h : LocalBlock (fun _ _ : Unit ↦ 1) (fun _ ↦ 1) (fun _ ↦ l) (fun _ ↦ l)
      (fun _ ↦ x) (fun _ ↦ Equiv.refl _) A) :
    l * A ≤ x ^ 2 := by
  let s := -x / l
  have hs : x + l * s = 0 := by simp [s, mul_div_cancel₀ _ hl.ne']
  have ht := h (fun _ ↦ s) (by simp [hs])
  simp only [Fintype.sum_unique, one_mul] at ht
  linarith only [mul_nonpos_of_nonneg_of_nonpos hl.le ht, sq_nonneg (x + l * s)]

/-- On one chain the two endpoint tests suffice. The chain has mass `l * r`,
and its two edges contribute `l * y` and `x * r`. -/
theorem single_chain_square {l r x y A D : ℝ} (hl : 0 < l) (hr : 0 < r)
    (hA : LocalBlock (fun _ _ : Unit ↦ 1) (fun _ ↦ 1) (fun _ ↦ l) (fun _ ↦ l)
      (fun _ ↦ x) (fun _ ↦ Equiv.refl _) A)
    (hD : LocalBlock (fun _ _ : Unit ↦ 1) (fun _ ↦ 1) (fun _ ↦ r) (fun _ ↦ r)
      (fun _ ↦ y) (fun _ ↦ Equiv.refl _) D) :
    l * r * (l * D + 2 * x * y + A * r) ≤ (l * y + x * r) ^ 2 := by
  linarith only [mul_le_mul_of_nonneg_left (endpoint_square hl hA) (sq_nonneg r),
    mul_le_mul_of_nonneg_left (endpoint_square hr hD) (sq_nonneg l)]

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
  have : Nonempty M := by
    by_contra he
    have : IsEmpty M := not_nonempty_iff.mp he
    simp at hW
  have hconn := cutConnected_of_top B E r R hB hE hR hRp hdown hc
  obtain ⟨z, hz, h⟩ := vertex_minimum B E l r L R τ hB hE hl hr hL hR hLp hRp
    hconn hp A D f g hA hD
  rw [le_div_iff₀ hW]
  linarith only [mul_nonpos_of_nonneg_of_nonpos hW.le h, congrArg (· ^ 2) hz]

end FlaggedSkewSchur
