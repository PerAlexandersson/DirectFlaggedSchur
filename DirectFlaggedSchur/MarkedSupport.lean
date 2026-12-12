/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.SplitCounts
public import DirectFlaggedSchur.Reservation
import DirectFlaggedSchur.ReservationEntry
import DirectFlaggedSchur.RightCapacity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Support of marked entries at a tight set -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D : Finset (Cell m w)} {γ : Fin n → ℕ} {Z : Finset (Fin n)}
variable {q : Factors m w}

/-- A tight set allows extra letters outside the set and marks in tall columns. -/
@[expose] def AllowedRequest (Z : Finset (Fin n)) (i : Request D n) : Prop :=
  match i with
  | .inl a => a ∉ Z
  | .inr p => p.val.2 ∈ tall D Z.card

private theorem left_corner_booked (p : Corner D) (j : Request D n)
    (y : Option (Cell m w)) :
    p.val.2 ∈ booked (.inr p) j y p.val.1 :=
  mem_union_left _ (by simp [markSet])

private theorem right_corner_booked (i : Request D n) (p : Corner D)
    {y : Option (Cell m w)} (hy : y ∈ choices i (.inr p)) :
    p.val.2 ∈ booked i (.inr p) y p.val.1 := by
  classical
  have hn : y = none ∨ i = Sum.inr p := by
    cases i with
    | inl a => exact Or.inl (mem_singleton.mp hy)
    | inr r =>
      by_cases h : r = p
      · exact Or.inr (congrArg Sum.inr h)
      · left
        by_cases he : r.val.2 = p.val.2
        · exact (notMem_empty y (by simpa only [choices, ite_eq_right h, ite_eq_left he]
            using hy)).elim
        · simpa only [choices, ite_eq_right h, ite_eq_right he, mem_singleton] using hy
  rcases hn with rfl | rfl
  · exact mem_union_right _ (by simp [markSet])
  · exact left_corner_booked p (.inr p) y

private theorem booked_tall {i j : Request D n} {y : Option (Cell m w)}
    (hs : short D Z.card ⊆ (D \ booked i j y false) \ booked i j y true)
    (p : Corner D) (hp : p.val.2 ∈ booked i j y p.val.1) : p.val.2 ∈ tall D Z.card := by
  refine mem_filter.mpr ⟨p.property.1, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  apply lt_of_not_ge
  intro h
  have hx := mem_sdiff.mp (hs (mem_filter.mpr ⟨p.property.1, h⟩))
  cases hb : p.val.1
  · exact (mem_sdiff.mp hx.1).2 (hb ▸ hp)
  · exact hx.2 (hb ▸ hp)

/-- A nonzero marked entry gives the tall-column lower bounds on tight
letters and requires both requests to respect tightness. -/
theorem marked_support (ht : Tight D γ Z) (hq : Admissible D n q)
    {i j : Request D n} (h : markedMatrix D q γ i j ≠ 0) :
    (∀ z ∈ Z, (tallCols D Z.card).card ≤ γ z) ∧
      AllowedRequest Z i ∧ AllowedRequest Z j := by
  classical
  change markedEntry D q γ i j ≠ 0 at h
  rw [markedEntry_eq_reserved] at h
  obtain ⟨y, hy, hn⟩ := exists_ne_zero_of_sum_ne_zero h
  let S := (D \ booked i j y false) \ booked i j y true
  let δ := addRequest (addRequest γ i) j
  have hS : S ⊆ D := sdiff_subset.trans sdiff_subset
  change innerWeight n q (booked i j y true) * fillingSum S q δ ≠ 0 at hn
  have hf : fillingSum S q δ ≠ 0 := fun hz ↦ hn (by rw [hz, mul_zero])
  have hr := hq.mono hS
  obtain ⟨T, hT, he⟩ := (fillingSum_pos_iff hr δ).mp
    (lt_of_le_of_ne (fillingSum_nonneg hr δ) (Ne.symm hf))
  have hg : γ ≤ multiplicity T := he ▸ (addRequest_ge γ i).trans
    (addRequest_ge (addRequest γ i) j)
  obtain ⟨heq, hs, _, _⟩ := tight_filling hS ht hT hg
  have hc : ∀ a ∈ Z, δ a = γ a := by
    intro a ha
    rw [← he]
    exact heq a ha
  refine ⟨tight_content_lower ht hS hT hg, ?_, ?_⟩
  · cases i with
    | inl a =>
      intro ha
      have hle := addRequest_ge (addRequest γ (Sum.inl a : Request D n)) j a
      have hinc : addRequest γ (Sum.inl a : Request D n) a = γ a + 1 := by
        simp [addRequest, extra]
      have hh := hc a ha
      change addRequest (addRequest γ (Sum.inl a : Request D n)) j a = γ a at hh
      lia
    | inr p => exact booked_tall hs p (left_corner_booked p j y)
  · cases j with
    | inl a =>
      intro ha
      have hle := addRequest_ge γ i a
      have hinc : addRequest (addRequest γ i) (Sum.inl a : Request D n) a =
          addRequest γ i a + 1 := by simp [addRequest, extra]
      have hh := hc a ha
      change addRequest (addRequest γ i) (Sum.inl a : Request D n) a = γ a at hh
      lia
    | inr p => exact booked_tall hs p (right_corner_booked i p hy)

end FlaggedSkewSchur
