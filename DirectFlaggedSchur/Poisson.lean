/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.VertexLabels
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Tactic.Ring

/-! # Potentials for a finite weighted graph

Any linear combination that vanishes on all label changes has constant
coefficients. It therefore vanishes on every vector of sum zero.
-/

public section

namespace FlaggedSkewSchur

open Finset

/-- A zero-sum load on a finite connected graph with symmetric nonnegative
weights is the Laplacian of a potential. -/
theorem exists_potential {T : Type} [Fintype T] [Nonempty T]
    (w : T → T → ℝ) (hw : ∀ i j, 0 ≤ w i j) (hs : ∀ i j, w i j = w j i)
    (hc : ∀ h : T → ℝ, (∀ i j, 0 < w i j → h i = h j) → ∀ i j, h i = h j)
    (g : T → ℝ) (hg : ∑ i, g i = 0) :
    ∃ h : T → ℝ, ∀ i, ∑ j, w i j * (h i - h j) = g i := by
  classical
  suffices g ∈ LinearMap.range (labelChange w) by
    obtain ⟨x, rfl⟩ := this
    exact ⟨x, fun i ↦ (labelChange_apply w x i).symm⟩
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro f hf
  obtain ⟨h, rfl⟩ := (dotProductEquiv ℝ T).surjective f
  have he := (Submodule.mem_dualAnnihilator _).mp hf (labelChange w h) ⟨h, rfl⟩
  change ∑ i, h i * labelChange w h i = 0 at he
  simp only [labelChange_apply, mul_sum] at he
  have energy : ∑ i, ∑ j, w i j * (h i - h j) ^ 2 = 0 := by
    conv_rhs => rw [← zero_add (0 : ℝ), ← he]; rhs; rw [sum_comm]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    rw [hs j i]
    ring
  have eq := hc h fun i j hij ↦ by
    have row := congrFun ((Fintype.sum_eq_zero_iff_of_nonneg fun i ↦ sum_nonneg fun j _ ↦
      mul_nonneg (hw i j) (sq_nonneg (h i - h j))).mp energy) i
    have col := congrFun ((Fintype.sum_eq_zero_iff_of_nonneg fun j ↦
      mul_nonneg (hw i j) (sq_nonneg (h i - h j))).mp row) j
    simpa [hij.ne', sub_eq_zero] using col
  change ∑ i, h i * g i = 0
  simp only [fun i ↦ eq i (Classical.arbitrary T), ← mul_sum, hg, mul_zero]

end FlaggedSkewSchur
