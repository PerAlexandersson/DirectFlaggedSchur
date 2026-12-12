/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Cells

/-! # Column excess in the one-letter case -/

public section

namespace FlaggedSkewSchur

open Finset Matrix

variable {m w : ℕ}

private theorem strip_iff_card_image (D : Finset (Cell m w)) :
    Strip D ↔ (D.image Prod.snd).card = D.card :=
  card_image_iff.symm

/-- A diagram is a strip precisely when no column contains extra cells. -/
theorem strip_iff_excess_zero (D : Finset (Cell m w)) : Strip D ↔ excess D = 0 := by
  have hle : (D.image Prod.snd).card ≤ D.card := card_image_le
  rw [strip_iff_card_image, excess, Nat.sub_eq_zero_iff_le]
  exact ⟨fun h ↦ h.ge, le_antisymm hle⟩

/-- With two excess cells, deleting two distinct cells produces a strip precisely
when every originally occupied column stays occupied. -/
theorem strip_erase_iff (D : Finset (Cell m w)) (x y : Cell m w)
    (hx : x ∈ D) (hy : y ∈ D) (hne : x ≠ y) (he : excess D = 2) :
    Strip ((D.erase x).erase y) ↔ ((D.erase x).erase y).image Prod.snd = D.image Prod.snd := by
  have hxy : y ∈ D.erase x := mem_erase.mpr ⟨hne.symm, hy⟩
  have hcard : ((D.erase x).erase y).card = (D.image Prod.snd).card := by
    rw [card_erase_of_mem hxy, card_erase_of_mem hx]
    have hle : (D.image Prod.snd).card ≤ D.card := card_image_le
    unfold excess at he
    lia
  rw [strip_iff_card_image, hcard]
  refine ⟨fun h ↦ eq_of_subset_of_card_le ?_ h.ge, fun h ↦ congrArg Finset.card h⟩
  exact image_subset_image ((erase_subset y (D.erase x)).trans (erase_subset x D))

private theorem card_le_erase_card_add_one (D : Finset (Cell m w)) (x : Cell m w) :
    D.card ≤ (D.erase x).card + 1 := by
  have h : D.card - 1 ≤ (D.erase x).card := pred_card_le_card_erase
  lia

/-- One deletion cannot remove two excess cells. -/
theorem not_strip_erase_of_two (D : Finset (Cell m w)) (he : excess D = 2) (x : Cell m w) :
    ¬ Strip (D.erase x) := by
  intro h
  have heq := (strip_iff_card_image _).mp h
  have hle := card_le_card (image_subset_image (f := Prod.snd) (erase_subset x D))
  have hc := card_le_erase_card_add_one D x
  unfold excess at he
  lia

private theorem not_strip_of_excess_gt_two (D S : Finset (Cell m w)) (hs : S ⊆ D)
    (hc : D.card ≤ S.card + 2) (he : 2 < excess D) : ¬ Strip S := by
  intro hS
  have heq := (strip_iff_card_image S).mp hS
  have hle := card_le_card (image_subset_image (f := Prod.snd) hs)
  unfold excess at he
  lia

/-- Every entry vanishes when at least three cells must be removed to obtain a strip. -/
theorem oneBound_of_excess_gt_two (D : Finset (Cell m w)) (h : 2 < excess D) : OneBound D := by
  classical
  have hnone : ¬ Strip D := not_strip_of_excess_gt_two D D Subset.rfl (by lia) h
  have hone (x : Cell m w) : ¬ Strip (D.erase x) := by
    apply not_strip_of_excess_gt_two D _ (erase_subset x D) _ h
    have := card_le_erase_card_add_one D x
    lia
  have htwo (x y : Cell m w) : ¬ Strip ((D.erase x).erase y) := by
    apply not_strip_of_excess_gt_two D _
      ((erase_subset y (D.erase x)).trans (erase_subset x D)) _ h
    have := card_le_erase_card_add_one D x
    have := card_le_erase_card_add_one (D.erase x) y
    lia
  have hseconds (p : Corner D) : seconds p = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact htwo p.val.2 y (mem_filter.mp hy).2.2.2
  have hzero : oneMatrix D = 0 := by
    apply Matrix.ext
    intro i j
    change oneMatrix D i j = (0 : ℝ)
    cases i with
    | none =>
      cases j with
      | none => rw [oneMatrix_none_none, ite_eq_right hnone]
      | some q => rw [oneMatrix_none_some, ite_eq_right (hone q.val.2)]
    | some p =>
      cases j with
      | none => rw [oneMatrix_some_none, ite_eq_right (hone p.val.2)]
      | some q =>
        change oneEntry D (some p) (some q) = 0
        by_cases hpq : p = q
        · simp only [oneEntry, ite_eq_left hpq, hseconds, card_empty, Nat.cast_zero]
        · have hf : ¬ (p.val.2 ≠ q.val.2 ∧ Strip ((D.erase p.val.2).erase q.val.2)) :=
            fun hh ↦ htwo p.val.2 q.val.2 hh.2
          simp only [oneEntry, ite_eq_right hpq, ite_eq_right hf]
  intro x y hx
  rw [hzero, Matrix.zero_mulVec, dotProduct_zero] at hx
  exact (lt_irrefl _ hx).elim

/-- If the diagram has exactly one excess cell, there is a comparable pair in its
repeated column, and removing the smaller member produces a strip. -/
theorem exists_comparable_same_column_of_excess_le_one (D : Finset (Cell m w))
    (h : ¬ Strip D) (he : excess D ≤ 1) :
    ∃ u ∈ D, ∃ v ∈ D, u < v ∧ u.2 = v.2 ∧ Strip (D.erase u) := by
  have hpos : excess D ≠ 0 := fun hzero ↦ h ((strip_iff_excess_zero D).mpr hzero)
  have hlt : (D.image Prod.snd).card < D.card := by
    unfold excess at hpos
    lia
  have ordered (u v : Cell m w) (hu : u ∈ D) (hv : v ∈ D)
      (hrow : u.1 < v.1) (hcol : u.2 = v.2) :
      ∃ u ∈ D, ∃ v ∈ D, u < v ∧ u.2 = v.2 ∧ Strip (D.erase u) := by
    have huv : u < v := lt_of_le_of_ne (Prod.le_def.mpr ⟨hrow.le, hcol.le⟩)
      (fun hh ↦ hrow.ne (congrArg Prod.fst hh))
    refine ⟨u, hu, v, hv, huv, hcol, (strip_iff_card_image _).mpr ?_⟩
    have himg : (D.erase u).image Prod.snd = D.image Prod.snd := by
      apply Subset.antisymm (image_subset_image (erase_subset u D))
      intro c hc
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hc
      by_cases hzu : z = u
      · subst z
        exact mem_image.mpr ⟨v, mem_erase.mpr ⟨huv.ne.symm, hv⟩, hcol.symm⟩
      · exact mem_image.mpr ⟨z, mem_erase.mpr ⟨hzu, hz⟩, rfl⟩
    rw [himg, card_erase_of_mem hu]
    unfold excess at he
    lia
  obtain ⟨x, hx, y, hy, hne, hcol⟩ := exists_ne_map_eq_of_card_image_lt hlt
  have hrow : x.1 ≠ y.1 := fun hh ↦ hne (Prod.ext hh hcol)
  rcases lt_or_gt_of_ne hrow with hxy | hyx
  · exact ordered x y hx hy hxy hcol
  · exact ordered y x hy hx hyx hcol.symm

end FlaggedSkewSchur
