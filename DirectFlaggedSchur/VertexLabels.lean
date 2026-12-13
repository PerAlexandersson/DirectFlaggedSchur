/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Finset.Max

/-! # One linear equation per vertex

Only differences of labels occur, so one label can serve as the extra coordinate.
In the homogeneous system a largest label propagates to all neighbors.
-/

public section

namespace FlaggedSkewSchur

open Finset

variable {V : Type} [Fintype V]

/-- The linear change in the vertex equations when the labels change by x. -/
noncomputable def labelChange (w : V → V → ℝ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
  let p (i : V) : (V → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  LinearMap.pi fun i ↦ ∑ j, w i j • (p i - p j)

theorem labelChange_apply (w : V → V → ℝ) (x : V → ℝ) (i : V) :
    labelChange w x i = ∑ j, w i j * (x i - x j) := by
  simp [labelChange, LinearMap.sum_apply]

private theorem max_label (w : V → V → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hc : ∀ p : V → Prop, (∀ i j, 0 < w i j → p i → p j) → ∀ i j, p i → p j)
    (d : V → ℝ) (hd : ∀ i, 0 ≤ d i) (k : V) (hk : 0 < d k)
    (x : V → ℝ) (hz : 0 ≤ x k)
    (h : ∀ i, (∑ j, w i j * (x i - x j)) + d i * x k = 0) : x = 0 := by
  obtain ⟨m, _, hm⟩ := univ.exists_max_image x ⟨k, mem_univ _⟩
  have he : ∀ i, x i = x m := by
    refine fun i ↦ hc (fun j ↦ x j = x m) ?_ m i rfl
    intro u v huv hu
    have hn (j : V) : 0 ≤ w u j * (x u - x j) :=
      mul_nonneg (hw u j) (sub_nonneg.mpr (hu.symm ▸ hm j (mem_univ j)))
    have hsum : ∑ j, w u j * (x u - x j) = 0 :=
      le_antisymm ((le_add_of_nonneg_right (mul_nonneg (hd u) hz)).trans_eq (h u))
        (sum_nonneg fun j _ ↦ hn j)
    have ht := congrFun ((Fintype.sum_eq_zero_iff_of_nonneg hn).mp hsum) v
    exact (sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left huv.ne')).symm.trans hu
  have hk0 : x k = 0 := by
    simpa only [he, sub_self, mul_zero, sum_const_zero, zero_add,
      mul_eq_zero, hk.ne', false_or] using h k
  exact funext fun i ↦ (he i).trans ((he k).symm.trans hk0)

/-- Use the label at k for the extra coordinate, keeping one unknown per vertex. -/
theorem vertex_labels (w : V → V → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hc : ∀ p : V → Prop, (∀ i j, 0 < w i j → p i → p j) → ∀ i j, p i → p j)
    (d : V → ℝ) (hd : ∀ i, 0 ≤ d i) (k : V) (hk : 0 < d k) (f : V → ℝ) :
    ∃ (x : V → ℝ) (z : ℝ), ∀ i, (∑ j, w i j * (x i - x j)) + d i * z = f i := by
  let A := labelChange w + (LinearMap.proj k : (V → ℝ) →ₗ[ℝ] ℝ).smulRight d
  have act (x : V → ℝ) (i : V) :
      A x i = (∑ j, w i j * (x i - x j)) + d i * x k := by
    simp [A, labelChange_apply, mul_comm (x k)]
  have hinj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    have hpos (x : V → ℝ) (hx : A x = 0) (hz : 0 ≤ x k) : x = 0 :=
      max_label w hw hc d hd k hk x hz (fun i ↦ (act x i).symm.trans (congrFun hx i))
    intro x hx
    rcases le_total 0 (x k) with hz | hz
    · exact hpos x hx hz
    · exact neg_eq_zero.mp (hpos (-x) (by rw [map_neg, hx, neg_zero]) (neg_nonneg.mpr hz))
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective.mp hinj) f
  exact ⟨x, x k, fun i ↦ (act x i).symm.trans (congrFun hx i)⟩

end FlaggedSkewSchur
