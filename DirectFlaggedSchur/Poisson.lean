/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.VertexLabels
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Data.Finset.Max

/-! # Potentials for a finite weighted graph

Any linear combination that vanishes on all label changes has constant
coefficients. It therefore vanishes on every vector of sum zero.
-/

public section

namespace FlaggedSkewSchur

open Finset

variable {T : Type} [Fintype T]

/-- Raising the label at k by one transfers weight from each neighbor to k.
Test this change against a linear combination with coefficients h. -/
theorem slope_transfer [DecidableEq T] (w : T → T → ℝ) (hs : ∀ i j, w i j = w j i)
    (h : T → ℝ) (k : T) :
    ∑ i, h i * labelChange w (fun j ↦ if j = k then 1 else 0) i =
      ∑ i, w k i * (h k - h i) := by
  simp only [labelChange_apply, mul_sub, sum_sub_distrib, ← sum_mul]
  simp only [mul_ite, mul_one,
    mul_zero, sum_ite_eq', mem_univ, ite_true]
  rw [mul_comm (h k)]
  exact congrArg (_ - ·) (sum_congr rfl fun i _ ↦ by rw [hs i k, mul_comm])

/-- At a prescribed coordinate, zero total slope suffices. A linear combination
unchanged by every label adjustment must have constant coefficients. -/
theorem balance_slopes [Nonempty T]
    (w : T → T → ℝ) (hw : ∀ i j, 0 ≤ w i j) (hs : ∀ i j, w i j = w j i)
    (hc : ∀ p : T → Prop, (∀ i j, 0 < w i j → p i → p j) → ∀ i j, p i → p j)
    (g : T → ℝ) (hg : ∑ i, g i = 0) :
    ∃ x : T → ℝ, ∀ i, ∑ j, w i j * (x i - x j) = g i := by
  classical
  suffices g ∈ LinearMap.range (labelChange w) by
    obtain ⟨x, rfl⟩ := this
    exact ⟨x, fun i ↦ (labelChange_apply w x i).symm⟩
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro f hf
  obtain ⟨h, rfl⟩ := (dotProductEquiv ℝ T).surjective f
  obtain ⟨m, _, hm⟩ := univ.exists_max_image h univ_nonempty
  have eq (i : T) : h i = h m := by
    refine hc (fun k ↦ h k = h m) ?_ m i rfl
    intro k j hkj hk
    have he : ∑ l, w k l * (h k - h l) = 0 := by
      rw [← slope_transfer w hs h k]
      exact (Submodule.mem_dualAnnihilator _).mp hf _ ⟨_, rfl⟩
    have hn (l : T) : 0 ≤ w k l * (h k - h l) :=
      mul_nonneg (hw k l) (sub_nonneg.mpr (hk.symm ▸ hm l (mem_univ l)))
    have hj := congrFun ((Fintype.sum_eq_zero_iff_of_nonneg hn).mp he) j
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hj).resolve_left hkj.ne')).symm.trans hk
  change ∑ i, h i * g i = 0
  simp only [eq, ← mul_sum, hg, mul_zero]

/-- A zero-sum load on a finite connected graph with symmetric nonnegative
weights is the Laplacian of a potential. -/
theorem exists_potential {T : Type} [Fintype T] [Nonempty T]
    (w : T → T → ℝ) (hw : ∀ i j, 0 ≤ w i j) (hs : ∀ i j, w i j = w j i)
    (hc : ∀ h : T → ℝ, (∀ i j, 0 < w i j → h i = h j) → ∀ i j, h i = h j)
    (g : T → ℝ) (hg : ∑ i, g i = 0) :
    ∃ h : T → ℝ, ∀ i, ∑ j, w i j * (h i - h j) = g i := by
  classical
  refine balance_slopes w hw hs ?_ g hg
  intro p hp i j hi
  have he := hc (fun k ↦ if p k then 1 else 0) (fun u v huv ↦ by
    have eq : p u ↔ p v := ⟨hp u v huv, hp v u ((hs u v) ▸ huv)⟩
    simp only [eq]) i j
  by_contra hj
  simp [hi, hj] at he

end FlaggedSkewSchur
