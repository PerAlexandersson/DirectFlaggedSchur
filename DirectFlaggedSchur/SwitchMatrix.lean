/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.LocalBlock
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # The matrix of a weighted switch at fixed endpoints -/

public section

namespace FlaggedSkewSchur

open Finset Matrix

variable {S M : Type} [Fintype S] [Fintype M]
  (B : S → M → ℝ) (e : M → ℝ) (l : S → ℝ) (τ : S → Equiv.Perm M)

open Classical in
/-- Each chain contributes its endpoint mass in the column of its switched middle. -/
@[expose] noncomputable def switchMatrix : Matrix M M ℝ :=
  Matrix.of fun i j ↦ ∑ s, if τ s i = j then l s * (B s i * e i) else 0

omit [Fintype M] in
theorem switchMatrix_symm (hi : ∀ s i, τ s (τ s i) = i)
    (hp : ∀ s i, B s (τ s i) * e (τ s i) = B s i * e i) :
    (switchMatrix B e l τ).IsSymm := by
  classical
  apply Matrix.IsSymm.ext
  intro i j
  simp only [switchMatrix, Matrix.of_apply]
  apply sum_congr rfl
  intro s _
  by_cases h : τ s i = j
  · subst j
    simp only [hi, hp, ite_true]
  · have hn : τ s j ≠ i := fun he ↦ h (by rw [← he, hi])
    simp [hn, h]

theorem switchMatrix_mulVec (a : M → ℝ) (i : M) :
    (switchMatrix B e l τ *ᵥ a) i = ∑ s, l s * (B s i * e i) * a (τ s i) := by
  classical
  simp only [mulVec, dotProduct, switchMatrix, Matrix.of_apply, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

theorem switchMatrix_ones (L : M → ℝ) (hL : ∀ i, ∑ s, B s i * l s = L i) :
    switchMatrix B e l τ *ᵥ 1 = fun i ↦ e i * L i := by
  funext i
  rw [switchMatrix_mulVec, ← hL, mul_sum]
  exact sum_congr rfl fun s _ ↦ by simp only [Pi.one_apply]; ring

theorem switchMatrix_quad (a : M → ℝ) :
    a ⬝ᵥ switchMatrix B e l τ *ᵥ a =
      ∑ s, l s * ∑ i, B s i * e i * (a i * a (τ s i)) := by
  simp only [dotProduct, switchMatrix_mulVec, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun s _ ↦ sum_congr rfl fun i _ ↦ by ring

end FlaggedSkewSchur
