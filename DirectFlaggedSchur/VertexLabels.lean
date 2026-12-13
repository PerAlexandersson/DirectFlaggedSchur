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
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # One linear equation per vertex

Pin one label and use the extra coordinate as the remaining unknown.
In the homogeneous system a largest label propagates to all neighbors.
-/

public section

namespace FlaggedSkewSchur

open Finset

variable {V : Type} [Fintype V]

private theorem max_label (w : V → V → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hc : ∀ p : V → Prop, (∀ i j, 0 < w i j → p i → p j) → ∀ i j, p i → p j)
    (d : V → ℝ) (hd : ∀ i, 0 ≤ d i) (k : V) (hk : 0 < d k)
    (x : V → ℝ) (z : ℝ) (hz : 0 ≤ z)
    (h : ∀ i, (∑ j, w i j * (x i - x j)) + d i * z = 0) (hx : x k = 0) :
    x = 0 ∧ z = 0 := by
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
  have hzero : x = 0 := funext fun i ↦ (he i).trans ((he k).symm.trans hx)
  refine ⟨hzero, ?_⟩
  have heq := h k
  rw [hzero] at heq
  simpa [hk.ne'] using heq

/-- Solve the vertex equations with one extra variable and a pinned label. -/
theorem vertex_labels (w : V → V → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hc : ∀ p : V → Prop, (∀ i j, 0 < w i j → p i → p j) → ∀ i j, p i → p j)
    (d : V → ℝ) (hd : ∀ i, 0 ≤ d i) (k : V) (hk : 0 < d k) (f : V → ℝ) :
    ∃ (x : V → ℝ) (z : ℝ), ∀ i, (∑ j, w i j * (x i - x j)) + d i * z = f i := by
  let A : ((V → ℝ) × ℝ) →ₗ[ℝ] ((V → ℝ) × ℝ) := {
    toFun p := (fun i ↦ (∑ j, w i j * (p.1 i - p.1 j)) + d i * p.2, p.1 k)
    map_add' p q := by
      refine Prod.ext (funext fun i ↦ ?_) rfl
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_sub_add_comm, mul_add,
        sum_add_distrib]
      abel
    map_smul' c p := by
      refine Prod.ext (funext fun i ↦ ?_) rfl
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        ← mul_sub, mul_add, mul_sum, mul_left_comm c] }
  have hinj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    have hpos (p : (V → ℝ) × ℝ) (hp : A p = 0) (hz : 0 ≤ p.2) : p = 0 := by
      have hh := max_label w hw hc d hd k hk p.1 p.2 hz
        (fun i ↦ congrFun (congrArg Prod.fst hp) i) (congrArg Prod.snd hp)
      exact Prod.ext hh.1 hh.2
    intro p hp
    rcases le_total 0 p.2 with hz | hz
    · exact hpos p hp hz
    · exact neg_eq_zero.mp (hpos (-p) (by rw [map_neg, hp, neg_zero]) (neg_nonneg.mpr hz))
  obtain ⟨p, hp⟩ := (LinearMap.injective_iff_surjective.mp hinj) (f, 0)
  exact ⟨p.1, p.2, fun i ↦ congrFun (congrArg Prod.fst hp) i⟩

end FlaggedSkewSchur
