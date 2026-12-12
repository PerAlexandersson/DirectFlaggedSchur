/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.SwitchPotential
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shifting a local quadratic block

Invariance under the switches identifies the two mixed terms in a constant
shift. The row sums then express the change using the orthogonality equation.
-/

public section

namespace FlaggedSkewSchur

open scoped BigOperators

variable {S M : Type} [Fintype S] [Fintype M]

/-- A local quadratic estimate restricted to the orthogonal hyperplane. -/
@[expose] def LocalBlock (B : S → M → ℝ) (e : M → ℝ) (l : S → ℝ) (L f : M → ℝ)
    (τ : S → Equiv.Perm M) (A : ℝ) : Prop :=
  ∀ a : M → ℝ, (∑ i, e i * (f i + L i * a i)) = 0 →
    A + 2 * (∑ i, e i * f i * a i) +
      (∑ s, l s * ∑ i, B s i * e i * (a i * a (τ s i))) ≤ 0

/-- The constant shift moves into the orthogonal hyperplane and contributes
the square of the shift times the total weighted row sum. -/
theorem LocalBlock.shift {B : S → M → ℝ} {e : M → ℝ} {l : S → ℝ} {L f : M → ℝ}
    {τ : S → Equiv.Perm M} {A : ℝ} (h : LocalBlock B e l L f τ A)
    (hL : ∀ i, ∑ s, B s i * l s = L i)
    (hp : ∀ s i, B s (τ s i) * e (τ s i) = B s i * e i) (a : M → ℝ) (c : ℝ)
    (he : (∑ i, e i * (f i + L i * a i)) = c * ∑ i, e i * L i) :
    A + 2 * (∑ i, e i * f i * a i) +
      (∑ s, l s * ∑ i, B s i * e i * (a i * a (τ s i))) ≤ c ^ 2 * ∑ i, e i * L i := by
  let d (i : M) := a i - c
  have ha (i : M) : a i = d i + c := by simp [d]
  let lin (u : M → ℝ) := ∑ i, e i * f i * u i
  let diag (u : M → ℝ) := ∑ i, e i * L i * u i
  let quad (u : M → ℝ) := ∑ s, l s * ∑ i, B s i * e i * (u i * u (τ s i))
  let mass := ∑ i, e i * L i
  let force := ∑ i, e i * f i
  have hshift (u : M → ℝ) : (∑ i, u i * a i) = (∑ i, u i * d i) + c * ∑ i, u i := by
    calc
      _ = ∑ i, u i * (d i + c) := Finset.sum_congr rfl fun i _ ↦ congrArg (u i * ·) (ha i)
      _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        rw [mul_comm (∑ i, u i) c]
  have hlin : lin a = lin d + c * force := hshift _
  have hdiag : diag a = diag d + c * mass := hshift _
  have hload (u : M → ℝ) : ∑ i, e i * (f i + L i * u i) = force + diag u := by
    simp only [force, diag, mul_add, Finset.sum_add_distrib, mul_assoc]
  have horth : force + diag d = 0 := by
    rw [hload, hdiag] at he
    linarith only [he]
  have hd := h d ((hload d).trans horth)
  change A + 2 * lin d + quad d ≤ 0 at hd
  have hweights (u : M → ℝ) : (∑ s, l s * ∑ i, B s i * e i * u i) = diag u := by
    calc
      _ = ∑ s, ∑ i, (B s i * l s) * (e i * u i) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i, ∑ s, (B s i * l s) * (e i * u i) := Finset.sum_comm
      _ = _ := by
        unfold diag
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_mul, hL i, mul_left_comm (L i), mul_assoc]
  have hmass : (∑ s, l s * ∑ i, B s i * e i) = mass := by
    simpa only [diag, mass, mul_one] using hweights (fun _ ↦ 1)
  have hperm (s : S) : (∑ i, B s i * e i * d (τ s i)) = ∑ i, B s i * e i * d i := by
    calc
      _ = ∑ i, B s (τ s i) * e (τ s i) * d (τ s i) := by
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hp s i]
      _ = _ := Equiv.sum_comp (τ s) (fun i ↦ B s i * e i * d i)
  have hquad : quad a = quad d + 2 * c * diag d + c ^ 2 * mass := by
    calc
      quad a = ∑ s, ((l s * ∑ i, B s i * e i * (d i * d (τ s i))) +
          c * (l s * ∑ i, B s i * e i * d i) + c * (l s * ∑ i, B s i * e i * d (τ s i)) +
          c ^ 2 * (l s * ∑ i, B s i * e i)) := by
        unfold quad
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ha i, ha (τ s i)]
        ring
      _ = _ := by
        simp only [hperm, Finset.sum_add_distrib, ← Finset.mul_sum, hweights, hmass, quad]
        ring
  change A + 2 * lin a + quad a ≤ c ^ 2 * mass
  rw [hlin, hquad]
  calc
    _ = (A + 2 * lin d + quad d) + 2 * c * (force + diag d) + c ^ 2 * mass := by ring
    _ ≤ _ := by
      rw [horth, mul_zero, add_zero]
      exact add_le_of_nonpos_left hd

end FlaggedSkewSchur
