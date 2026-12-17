/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.RankCounts
public import DirectFlaggedSchur.WeightedSupport
public import DirectFlaggedSchur.SortContent
import DirectFlaggedSchur.CellColumns
import DirectFlaggedSchur.PlaceColumns
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Sort

/-! # Realizing full column placements as semistandard fillings -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D : Finset (Cell m w)} {γ : Fin n → ℕ} {q : Factors m w}

/-- The upper suffix and the lower prefix through a common column c
meet in some original column after any two row permutations. -/
theorem shared_column {R S : Finset (Fin w)} (p : Equiv.Perm R) (q : Equiv.Perm S)
    {c : Fin w} (hr : c ∈ R) (hs : c ∈ S)
    (hleft : ∀ i ∈ R, i ≤ c → i ∈ S) (hright : ∀ i ∈ S, c ≤ i → i ∈ R) :
    ∃ i : R, ∃ j : S, c ≤ i.val ∧ j.val ≤ c ∧ (p i).val = (q j).val := by
  let A := R.attach.filter fun i ↦ c ≤ i.val
  let B := S.attach.filter fun j ↦ j.val ≤ c
  have hsub : R ∪ S ⊆ R.filter (c ≤ ·) ∪ S.filter (· ≤ c) := by
    intro i hi
    simp only [mem_union, mem_filter] at hi ⊢
    grind
  have hc : c ∈ R.filter (c ≤ ·) ∩ S.filter (· ≤ c) := by simp [hr, hs]
  have hcard : (R ∪ S).card < (A.image (Subtype.val ∘ p)).card +
      (B.image (Subtype.val ∘ q)).card := by
    rw [card_image_of_injective _ (Subtype.val_injective.comp p.injective),
      card_image_of_injective _ (Subtype.val_injective.comp q.injective)]
    unfold A B
    rw [filter_attach (c ≤ ·), filter_attach (· ≤ c), card_map, card_map, card_attach,
      card_attach, ← card_union_add_card_inter]
    exact (card_le_card hsub).trans_lt (Nat.lt_add_of_pos_right (card_pos.mpr ⟨c, hc⟩))
  obtain ⟨k, hk⟩ := inter_nonempty_of_card_lt_card_add_card
    (image_subset_iff.mpr fun i _ ↦ mem_union_left _ (p i).property)
    (image_subset_iff.mpr fun j _ ↦ mem_union_right _ (q j).property) hcard
  obtain ⟨i, hi, rfl⟩ := mem_image.mp (mem_inter.mp hk).1
  obtain ⟨j, hj, he⟩ := mem_image.mp (mem_inter.mp hk).2
  exact ⟨i, j, (mem_filter.mp hi).2, (mem_filter.mp hj).2, he.symm⟩

/-- Sorting each row of a column-strict filling preserves strict columns. -/
theorem StrictColumns.sort_rows {T : D → Fin n} (h : StrictColumns T) (hD : Skew D) :
    ∃ e : Equiv.Perm D, (∀ x, (e x).val.1 = x.val.1) ∧ Semistandard (T ∘ e) := by
  -- Sort just the occupied cells of each row.
  let R (r : Fin m) := univ.filter fun j ↦ (r, j) ∈ D
  let a (r) := (R r).orderIsoOfFin rfl
  let f (r) (i : Fin (R r).card) := T ⟨(r, (a r i).val), (mem_filter.mp (a r i).property).2⟩
  let e (r) := ((a r).symm.toEquiv.trans (Tuple.sort (f r))).trans (a r).toEquiv
  let E : D → D := fun ⟨⟨r, i⟩, hi⟩ ↦
    let j := e r ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    ⟨(r, j.val), (mem_filter.mp j.property).2⟩
  have hinj : Function.Injective E := by
    rintro ⟨⟨r, i⟩, hi⟩ ⟨⟨s, j⟩, hj⟩ h
    obtain (rfl : r = s) := congrArg (fun x : D ↦ x.val.1) h
    have H := (e r).injective (Subtype.ext (congrArg (fun x : D ↦ x.val.2) h))
    exact Subtype.ext (Prod.ext rfl (congrArg Subtype.val H))
  have hrow (r i j) (hi : (r, i) ∈ D) (hj : (r, j) ∈ D) (hij : i ≤ j) :
      T (E ⟨(r, i), hi⟩) ≤ T (E ⟨(r, j), hj⟩) :=
    Tuple.monotone_sort (f r) ((a r).symm.monotone hij)
  refine ⟨Equiv.ofBijective E (Finite.injective_iff_bijective.mp hinj), fun _ ↦ rfl, ?_⟩
  rintro ⟨⟨r, c⟩, hx⟩ ⟨⟨s, d⟩, hy⟩
  constructor
  · rintro (rfl : r = s) hcd
    exact hrow _ _ _ hx hy hcd
  rintro (rfl : c = d) (hrs : r < s)
  have hr : c ∈ R r := mem_filter.mpr ⟨mem_univ _, hx⟩
  have hs : c ∈ R s := mem_filter.mpr ⟨mem_univ _, hy⟩
  obtain ⟨i, j, hi, hj, heq⟩ := shared_column (e r) (e s) hr hs
    (fun i hI hic ↦ mem_filter.mpr ⟨mem_univ _, hD _ (mem_filter.mp hI).2 _ hy _
      ⟨hrs.le, le_rfl⟩ ⟨le_rfl, hic⟩⟩)
    (fun j hJ hcj ↦ mem_filter.mpr ⟨mem_univ _, hD _ hx _ (mem_filter.mp hJ).2 _
      ⟨le_rfl, hcj⟩ ⟨hrs.le, le_rfl⟩⟩)
  have hiD := (mem_filter.mp i.property).2
  have hjD := (mem_filter.mp j.property).2
  exact (hrow r c _ hx hiD hi).trans_lt
    ((h (E ⟨_, hiD⟩) (E ⟨_, hjD⟩) heq hrs).trans_le (hrow s _ c hjD hy hj))

/-- A full placement becomes semistandard by sorting its columns and then its rows. -/
theorem Fits.exists_semistandard (h : Fits (height D) (Finsupp.equivFunOnFinite.symm γ))
    (hD : Skew D) (hc : (∑ i, γ i) = D.card) :
    ∃ T : D → Fin n, Semistandard T ∧ multiplicity T = γ := by
  obtain ⟨T, ht, hm⟩ := h.exists_strict hc
  obtain ⟨e, _, he⟩ := ht.sort_rows hD
  exact ⟨T ∘ e, he, (multiplicity_perm T e).trans hm⟩

theorem fillingSum_pos_iff_fits (hD : Skew D) (hq : Admissible D n q)
    (hc : (∑ i, γ i) = D.card) :
    0 < fillingSum D q γ ↔ Fits (height D) (Finsupp.equivFunOnFinite.symm γ) := by
  rw [fillingSum_pos_iff hq]
  exact ⟨fun ⟨_, ht, he⟩ ↦ he ▸ ht.fits, fun h ↦ h.exists_semistandard hD hc⟩

end FlaggedSkewSchur
