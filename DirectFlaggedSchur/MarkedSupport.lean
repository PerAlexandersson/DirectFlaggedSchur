/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.SplitCounts
public import DirectFlaggedSchur.Reservation
import DirectFlaggedSchur.ReservationEntry
import DirectFlaggedSchur.MarkedSymm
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

-- Only the first request needs to be examined. Even for a repeated
-- corner its cell is fixed, and symmetry handles the second request.
private theorem support_left (ht : Tight D γ Z) (hq : Admissible D n q)
    {i j : Request D n} (h : markedMatrix D q γ i j ≠ 0) :
    (∀ z ∈ Z, (tallCols D Z.card).card ≤ γ z) ∧ AllowedRequest Z i := by
  classical
  change markedEntry D q γ i j ≠ 0 at h
  rw [markedEntry_eq_reserved] at h
  obtain ⟨y, _, hn⟩ := exists_ne_zero_of_sum_ne_zero h
  let S := (D \ booked i j y false) \ booked i j y true
  let δ := addRequest (addRequest γ i) j
  have hS : S ⊆ D := sdiff_subset.trans sdiff_subset
  change innerWeight n q (booked i j y true) * fillingSum S q δ ≠ 0 at hn
  have hf := right_ne_zero_of_mul hn
  have hr := hq.mono hS
  obtain ⟨T, hT, he⟩ := (fillingSum_pos_iff hr δ).mp
    (lt_of_le_of_ne (fillingSum_nonneg hr δ) (Ne.symm hf))
  have hg : γ ≤ multiplicity T := he ▸ (addRequest_ge γ i).trans
    (addRequest_ge (addRequest γ i) j)
  obtain ⟨heq, hs, _, hall⟩ := tight_filling hS ht hT hg
  refine ⟨fun z hz ↦ (hall.le_multiplicity hT hz).trans_eq (heq z hz), ?_⟩
  cases i with
  | inl a =>
    intro ha
    have hle := addRequest_ge (addRequest γ (Sum.inl a : Request D n)) j a
    change addRequest γ (Sum.inl a : Request D n) a ≤ δ a at hle
    rw [← he, heq a ha] at hle
    simp [addRequest, extra] at hle
  | inr p =>
    refine mem_tall.mpr ⟨p.property.1, lt_of_not_ge fun hshort ↦ ?_⟩
    have hx := mem_sdiff.mp (hs (mem_short.mpr ⟨p.property.1, hshort⟩))
    cases hp : p.val.1
    · exact (mem_sdiff.mp hx.1).2 (mem_union_left _ (by simp [markSet, hp]))
    · exact hx.2 (mem_union_left _ (by simp [markSet, hp]))

/-- A nonzero marked entry gives the tall-column lower bounds on tight
letters and requires both requests to respect tightness. -/
theorem marked_support (ht : Tight D γ Z) (hq : Admissible D n q)
    {i j : Request D n} (h : markedMatrix D q γ i j ≠ 0) :
    (∀ z ∈ Z, (tallCols D Z.card).card ≤ γ z) ∧
      AllowedRequest Z i ∧ AllowedRequest Z j := by
  have hs := (markedMatrix_isSymm D q γ).apply i j
  obtain ⟨hl, hi⟩ := support_left ht hq h
  exact ⟨hl, hi, (support_left ht hq (hs.trans_ne h)).2⟩

end FlaggedSkewSchur
