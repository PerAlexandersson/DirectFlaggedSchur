/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Reservation

/-! # Prefix bounds for reservations -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D : Finset (Cell m w)}

private def BoundarySet (D C : Finset (Cell m w)) (inner : Bool) : Prop :=
  C ⊆ D ∧ ∀ x ∈ D, ∀ y ∈ C, (if inner then x ≤ y else y ≤ x) → x ∈ C

private theorem boundary_empty (inner : Bool) : BoundarySet D ∅ inner :=
  ⟨empty_subset _, fun _ _ _ hy _ ↦ (notMem_empty _ hy).elim⟩

private theorem boundary_union {C E : Finset (Cell m w)} {inner : Bool}
    (hC : BoundarySet D C inner) (hE : BoundarySet D E inner) :
    BoundarySet D (C ∪ E) inner := by
  refine ⟨union_subset hC.1 hE.1, fun x hx y hy hxy ↦ ?_⟩
  rcases mem_union.mp hy with hy | hy
  · exact mem_union_left _ (hC.2 x hx y hy hxy)
  · exact mem_union_right _ (hE.2 x hx y hy hxy)

private theorem boundary_mark (i : Request D n) (inner : Bool) :
    BoundarySet D (markSet i none inner) inner := by
  cases i with
  | inl a => exact boundary_empty inner
  | inr p =>
    by_cases h : p.val.1 = inner
    · simp only [markSet, h, ite_true, Option.getD_none]
      refine ⟨singleton_subset_iff.mpr p.property.1, fun x hx y hy hxy ↦ ?_⟩
      obtain rfl := mem_singleton.mp hy
      exact mem_singleton.mpr (p.property.2 x hx (h.symm ▸ hxy))
    · simpa only [markSet, ite_eq_right h] using (boundary_empty (D := D) inner)

private theorem mark_mem (i : Request D n) (inner : Bool) (x : Cell m w)
    (hx : x ∈ markSet i none inner) :
    ∃ p : Corner D, i = Sum.inr p ∧ p.val.1 = inner ∧ x = p.val.2 := by
  cases i with
  | inl a => exact (notMem_empty _ hx).elim
  | inr p =>
    by_cases h : p.val.1 = inner
    · have he : x = p.val.2 := by simpa [markSet, h] using hx
      exact ⟨p, rfl, h, he⟩
    · exact (notMem_empty _ (by simpa only [markSet, ite_eq_right h] using hx)).elim

private theorem booked_none (i j : Request D n)
    (h : ∀ p r : Corner D, i = Sum.inr p → j = Sum.inr r → p.val.2 ≠ r.val.2) :
    (∀ inner, BoundarySet D (booked i j none inner) inner) ∧
      Disjoint (booked i j none true) (booked i j none false) := by
  refine ⟨fun b ↦ boundary_union (boundary_mark i b) (boundary_mark j b),
    disjoint_left.mpr ?_⟩
  intro x hx hy
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · obtain ⟨p, hp, hi, _⟩ := mark_mem i true x hx
    obtain ⟨q, hq, ho, _⟩ := mark_mem i false x hy
    obtain rfl := Sum.inr.inj (hp.symm.trans hq)
    exact (by decide : true ≠ false) (hi.symm.trans ho)
  · obtain ⟨p, hp, _, hxp⟩ := mark_mem i true x hx
    obtain ⟨q, hq, _, hxq⟩ := mark_mem j false x hy
    exact h p q hp hq (hxp.symm.trans hxq)
  · obtain ⟨p, hp, _, hxp⟩ := mark_mem j true x hx
    obtain ⟨q, hq, _, hxq⟩ := mark_mem i false x hy
    exact h q p hq hp (hxq.symm.trans hxp)
  · obtain ⟨p, hp, hi, _⟩ := mark_mem j true x hx
    obtain ⟨q, hq, ho, _⟩ := mark_mem j false x hy
    obtain rfl := Sum.inr.inj (hp.symm.trans hq)
    exact (by decide : true ≠ false) (hi.symm.trans ho)

private theorem boundary_pair (p : Corner D) {z : Cell m w}
    (hz : Extreme (D.erase p.val.2) p.val.1 z) :
    BoundarySet D ({p.val.2} ∪ {z}) p.val.1 := by
  refine ⟨union_subset (singleton_subset_iff.mpr p.property.1)
    (singleton_subset_iff.mpr (mem_erase.mp hz.1).2), fun x hx y hy hxy ↦ ?_⟩
  rcases mem_union.mp hy with hy | hy
  · obtain rfl := mem_singleton.mp hy
    exact mem_union_left _ (mem_singleton.mpr (p.property.2 x hx hxy))
  · obtain rfl := mem_singleton.mp hy
    by_cases he : x = p.val.2
    · exact mem_union_left _ (mem_singleton.mpr he)
    · exact mem_union_right _ (mem_singleton.mpr (hz.2 x (mem_erase.mpr ⟨he, hx⟩) hxy))

private theorem booked_repeated (p : Corner D) {z : Cell m w}
    (hz : Extreme (D.erase p.val.2) p.val.1 z) :
    (∀ inner, BoundarySet D (booked (.inr p : Request D n) (.inr p) (some z) inner) inner) ∧
      Disjoint (booked (.inr p : Request D n) (.inr p) (some z) true)
        (booked (n := n) (.inr p) (.inr p) (some z) false) := by
  constructor
  · intro b
    by_cases h : p.val.1 = b
    · have he : BoundarySet D ({p.val.2} ∪ {z}) b := h ▸ boundary_pair p hz
      simpa [booked, markSet, h] using he
    · simpa [booked, markSet, h] using (boundary_empty (D := D) b)
  · cases hp : p.val.1 <;> simp [booked, markSet, hp]

/-- The booked inner cells form a prefix, the complement of the booked outer
cells forms a prefix, and the two reservations are compatible. -/
theorem booked_prefix (i j : Request D n) {y : Option (Cell m w)} (hy : y ∈ choices i j) :
    Prefix D (booked i j y true) ∧ Prefix D (D \ booked i j y false) ∧
      booked i j y true ⊆ D \ booked i j y false := by
  classical
  have h : (∀ b, BoundarySet D (booked i j y b) b) ∧
      Disjoint (booked i j y true) (booked i j y false) := by
    cases i with
    | inl a =>
      cases j <;> simp only [choices, mem_singleton] at hy <;> subst y <;>
        exact booked_none _ _ (by simp)
    | inr p =>
      cases j with
      | inl a =>
        simp only [choices, mem_singleton] at hy
        subst y
        exact booked_none _ _ (by simp)
      | inr q =>
        by_cases he : p = q
        · subst q
          have hy' : y ∈ (newlyExposed p).image some := by simpa [choices] using hy
          obtain ⟨z, hz, rfl⟩ := mem_image.mp hy'
          exact booked_repeated p (mem_filter.mp hz).2.1
        · by_cases hc : p.val.2 = q.val.2
          · simp [choices, he, hc] at hy
          · have hy' : y = none := by simpa [choices, he, hc] using hy
            subst y
            apply booked_none
            rintro p' q' hp' hq'
            obtain rfl := Sum.inr.inj hp'
            obtain rfl := Sum.inr.inj hq'
            exact hc
  refine ⟨h.1 true, ⟨sdiff_subset, ?_⟩, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨hyD, hyF⟩ := mem_sdiff.mp hy
    exact mem_sdiff.mpr ⟨hx, fun hxF ↦ hyF ((h.1 false).2 y hyD x hxF hxy)⟩
  · intro x hx
    exact mem_sdiff.mpr ⟨(h.1 true).1 hx, disjoint_left.mp h.2 hx⟩

end FlaggedSkewSchur
