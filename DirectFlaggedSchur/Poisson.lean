/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Potentials for a finite weighted graph

The energy identity identifies the kernel of the weighted Laplacian. Adding
the constant function equal to the sum of the input makes the operator invertible.
-/

public section

namespace FlaggedSkewSchur

open scoped BigOperators

/-- A zero-sum load on a finite connected graph with symmetric nonnegative
weights is the Laplacian of a potential. -/
theorem exists_potential {T : Type} [Fintype T] [Nonempty T]
    (w : T → T → ℝ) (hw : ∀ i j, 0 ≤ w i j) (hs : ∀ i j, w i j = w j i)
    (hc : ∀ h : T → ℝ, (∀ i j, 0 < w i j → h i = h j) → ∀ i j, h i = h j)
    (g : T → ℝ) (hg : ∑ i, g i = 0) :
    ∃ h : T → ℝ, ∀ i, ∑ j, w i j * (h i - h j) = g i := by
  let Δ (h : T → ℝ) (i : T) := ∑ j, w i j * (h i - h j)
  have hsum (h : T → ℝ) : ∑ i, Δ h i = 0 := by
    have hflip : (∑ i, ∑ j, w i j * h j) = ∑ i, ∑ j, w i j * h i := by
      calc
        _ = ∑ j, ∑ i, w i j * h j := Finset.sum_comm
        _ = _ := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hs j i]
    simp only [Δ, mul_sub, Finset.sum_sub_distrib, hflip, sub_self]
  have henergy (h : T → ℝ) :
      (∑ i, ∑ j, w i j * (h i - h j) ^ 2) = 2 * ∑ i, h i * Δ h i := by
    have hflip : (∑ i, ∑ j, h j * (w i j * (h j - h i))) =
        ∑ i, ∑ j, h i * (w i j * (h i - h j)) := by
      calc
        _ = ∑ j, ∑ i, h j * (w i j * (h j - h i)) := Finset.sum_comm
        _ = _ := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hs j i]
    calc
      _ = (∑ i, ∑ j, h i * (w i j * (h i - h j))) +
          (∑ i, ∑ j, h j * (w i j * (h j - h i))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = _ := by rw [hflip, two_mul]; simp only [Δ, Finset.mul_sum]
  let L : (T → ℝ) →ₗ[ℝ] (T → ℝ) := {
    toFun h i := Δ h i + ∑ j, h j
    map_add' u v := by
      funext i
      change Δ (u + v) i + (∑ j, (u + v) j) =
        (Δ u i + ∑ j, u j) + (Δ v i + ∑ j, v j)
      simp only [Δ, Pi.add_apply, add_sub_add_comm, mul_add, Finset.sum_add_distrib]
      abel
    map_smul' c h := by
      funext i
      change (∑ j, w i j * (c * h i - c * h j)) + (∑ j, c * h j) =
        c * (Δ h i + ∑ j, h j)
      have he (j : T) : w i j * (c * h i - c * h j) = c * (w i j * (h i - h j)) := by ring
      simp only [he, Δ, mul_add, Finset.mul_sum] }
  have hcard : (Fintype.card T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmean_zero (h : T → ℝ) (hh : ∑ i, L h i = 0) : ∑ j, h j = 0 := by
    change (∑ i, (Δ h i + ∑ j, h j)) = 0 at hh
    simp only [Finset.sum_add_distrib, hsum, zero_add, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left hcard
  have hker (h : T → ℝ) (hh : L h = 0) : h = 0 := by
    have hmean := hmean_zero h (by simp [hh])
    have hz (i : T) : Δ h i = 0 := by
      have he := congrFun hh i
      change Δ h i + (∑ j, h j) = 0 at he
      simpa only [hmean, add_zero] using he
    have he : ∑ i, ∑ j, w i j * (h i - h j) ^ 2 = 0 := by
      rw [henergy]
      simp [hz]
    have hn (i j : T) : 0 ≤ w i j * (h i - h j) ^ 2 := mul_nonneg (hw i j) (sq_nonneg _)
    have hrow (i : T) : ∑ j, w i j * (h i - h j) ^ 2 = 0 :=
      congrFun ((Fintype.sum_eq_zero_iff_of_nonneg
        fun i ↦ Finset.sum_nonneg fun j _ ↦ hn i j).mp he) i
    have hconst := hc h fun i j hp ↦ by
      have hterm := congrFun ((Fintype.sum_eq_zero_iff_of_nonneg (hn i)).mp (hrow i)) j
      have hsq := (mul_eq_zero.mp hterm).resolve_left hp.ne'
      exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hsq)
    funext i
    have hmul : (Fintype.card T : ℝ) * h i = 0 := by
      calc
        _ = ∑ j : T, h i := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ∑ j, h j := Finset.sum_congr rfl fun j _ ↦ hconst i j
        _ = 0 := hmean
    exact (mul_eq_zero.mp hmul).resolve_left hcard
  have hinj : Function.Injective L := (injective_iff_map_eq_zero L).mpr hker
  obtain ⟨h, hh⟩ := (LinearMap.injective_iff_surjective.mp hinj) g
  have hmean := hmean_zero h (by rw [hh, hg])
  refine ⟨h, fun i ↦ ?_⟩
  have he := congrFun hh i
  change Δ h i + (∑ j, h j) = g i at he
  simpa only [hmean, add_zero] using he

end FlaggedSkewSchur
