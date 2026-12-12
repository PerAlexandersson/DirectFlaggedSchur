/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Poisson
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Vertex potentials for the restricted switch inequality

We eliminate the middle variables. The resulting operator on the upper
rank is the Laplacian of a graph joining upper vertices with a common
middle neighbor. Only this graph needs to be connected.
-/

public section

namespace FlaggedSkewSchur

open Finset

variable {M T : Type} [Fintype M] [Fintype T]

/-- On the two upper ranks, prescribe the outgoing weighted sums on the
middle rank and balance the incoming sums at the upper vertices. -/
theorem switch_potential [Nonempty T] (E : M → T → ℝ) (L R : M → ℝ) (r : T → ℝ)
    (hE : ∀ i j, 0 ≤ E i j) (hL : ∀ i, 0 < L i) (hR : ∀ i, 0 < R i)
    (hr : ∀ j, 0 < r j) (hrow : ∀ i, ∑ j, E i j * r j = R i)
    (hc : ∀ h : T → ℝ,
      (∀ i j k, 0 < E i j → 0 < E i k → h j = h k) → ∀ j k, h j = h k)
    (f g : M → ℝ) (c : ℝ)
    (hbal : c * (∑ i, L i * R i) = ∑ i, (R i * f i + L i * g i)) :
    ∃ (x : M → ℝ) (y : T → ℝ),
      (∀ i, ∑ j, E i j * r j * (y j - x i) = g i) ∧
      ∀ j, ∑ i, E i j * (f i + L i * (y j - x i)) = c * ∑ i, E i j * L i := by
  let a (i : M) (j : T) := E i j * r j
  have ha (i) : ∑ j, a i j = R i := hrow i
  let w (j k : T) := ∑ i, a i j * a i k * (L i / R i)
  have hw₀ (i j k) : 0 ≤ a i j * a i k * (L i / R i) :=
    mul_nonneg (mul_nonneg (mul_nonneg (hE i j) (hr j).le) (mul_nonneg (hE i k) (hr k).le))
      (div_pos (hL i) (hR i)).le
  have hw (j k) : 0 ≤ w j k := sum_nonneg fun i _ ↦ hw₀ i j k
  have hs (j k) : w j k = w k j := sum_congr rfl fun i _ ↦ by rw [mul_comm (a i j)]
  have hconn (h : T → ℝ) (hh : ∀ j k, 0 < w j k → h j = h k) : ∀ j k, h j = h k := by
    refine hc h fun i j k hj hk ↦ hh j k ?_
    apply lt_of_lt_of_le _ (single_le_sum (f := fun l ↦ a l j * a l k * (L l / R l))
      (fun l _ ↦ hw₀ l j k) (mem_univ i))
    exact mul_pos (mul_pos (mul_pos hj (hr j)) (mul_pos hk (hr k))) (div_pos (hL i) (hR i))
  let b (i : M) := c * L i - f i - L i * g i / R i
  have hb : ∑ j, ∑ i, a i j * b i = 0 := by
    rw [sum_comm]
    simp only [← sum_mul, ha]
    have he (i) : R i * b i = c * (L i * R i) - (R i * f i + L i * g i) := by
      unfold b
      have := (hR i).ne'
      field_simp
      ring
    simp only [he, sum_sub_distrib, ← mul_sum, hbal, sub_self]
  obtain ⟨y, hy⟩ := exists_potential w hw hs hconn _ hb
  let x (i : M) := ((∑ k, a i k * y k) - g i) / R i
  refine ⟨x, y, ?_, ?_⟩
  · intro i
    change ∑ j, a i j * (y j - x i) = _
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, ha]
    unfold x
    rw [mul_div_cancel₀ _ (hR i).ne']
    ring
  intro j
  have he (i) : (∑ k, a i j * a i k * (L i / R i) * (y j - y k)) - a i j * b i =
      r j * (E i j * (f i + L i * (y j - x i)) - c * (E i j * L i)) := by
    have him (k) : a i j * a i k * (L i / R i) * (y j - y k) =
        a i j * (L i / R i) * (a i k * y j - a i k * y k) := by ring
    simp only [him, ← mul_sum, sum_sub_distrib, ← sum_mul, ha]
    unfold x b
    change (E i j * r j) * _ * _ - E i j * r j * _ = _
    have := (hR i).ne'
    field_simp
    ring
  have h := sub_eq_zero.mpr (hy j)
  unfold w at h
  simp only [sum_mul] at h
  rw [sum_comm, ← sum_sub_distrib] at h
  simp only [he, ← mul_sum, sum_sub_distrib] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (hr j).ne')

end FlaggedSkewSchur
