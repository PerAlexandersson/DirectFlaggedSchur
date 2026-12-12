/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Reservation

/-! # The size of a prefix with requests -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D : Finset (Cell m w)}

/-- A request contributes one cell to the left of the cut if it is an
earlier letter or an inner mark. -/
@[expose] def leftRequest (i : Request D (n + 1)) : ℕ :=
  match i with
  | .inl a => if a = Fin.last n then 0 else 1
  | .inr p => if p.val.1 then 1 else 0

private theorem sum_addRequest_add_markSet_card (γ : Fin (n + 1) → ℕ)
    (i : Request D (n + 1)) (y : Option (Cell m w)) :
    (∑ a, addRequest γ i (Fin.castSucc a)) + (markSet i y true).card =
      (∑ a, γ (Fin.castSucc a)) + leftRequest i := by
  cases i with
  | inl a =>
    by_cases ha : a = Fin.last n
    · subst a
      simp [addRequest, extra, markSet, leftRequest, Fin.castSucc_ne_last]
    · obtain ⟨b, rfl⟩ := Fin.eq_castSucc_of_ne_last ha
      simp [addRequest, extra, markSet, leftRequest, Fin.castSucc_ne_last,
        Finset.sum_add_distrib]
  | inr p =>
    cases hp : p.val.1 <;> simp [addRequest, markSet, leftRequest, hp]

private theorem markSet_disjoint_of_mem_choices (i j : Request D n) {y : Option (Cell m w)}
    (hy : y ∈ choices i j) (inner : Bool) :
    Disjoint (markSet i none inner) (markSet j y inner) := by
  classical
  cases i with
  | inl => simp [markSet]
  | inr p =>
    cases j with
    | inl => simp [markSet]
    | inr r =>
      have hcells : p.val.2 ≠ y.getD r.val.2 := by
        by_cases hp : p = r
        · subst r
          have hy' : y ∈ (newlyExposed p).image some := by simpa [choices] using hy
          obtain ⟨z, hz, rfl⟩ := mem_image.mp hy'
          have hz' : z ∈ D.erase p.val.2 := (mem_filter.mp hz).1
          exact (mem_erase.mp hz').1.symm
        · by_cases hc : p.val.2 = r.val.2
          · simp [choices, hp, hc] at hy
          · have hy' : y = none := by simpa [choices, hp, hc] using hy
            simpa [hy'] using hc
      by_cases hp : p.val.1 = inner <;> by_cases hr : r.val.1 = inner <;>
        simp [markSet, hp, hr, hcells]

/-- The left shape has size equal to the earlier-letter content plus the
number of requests belonging to the left side of the cut. -/
theorem prefix_size (γ : Fin (n + 1) → ℕ) (i j : Request D (n + 1))
    {y : Option (Cell m w)} (hy : y ∈ choices i j) {S : Finset (Cell m w)}
    (hA : booked i j y true ⊆ S)
    (hs : (∑ a, addRequest (addRequest γ i) j (Fin.castSucc a)) =
      (S \ booked i j y true).card) :
    S.card = (∑ a, γ (Fin.castSucc a)) + leftRequest i + leftRequest j := by
  have hi := sum_addRequest_add_markSet_card γ i none
  have hj := sum_addRequest_add_markSet_card (addRequest γ i) j y
  have hb : (booked i j y true).card = (markSet i none true).card + (markSet j y true).card :=
    card_union_of_disjoint (markSet_disjoint_of_mem_choices i j hy true)
  have hc := card_sdiff_add_card_eq_card hA
  rw [hb, ← hs] at hc
  lia

end FlaggedSkewSchur
