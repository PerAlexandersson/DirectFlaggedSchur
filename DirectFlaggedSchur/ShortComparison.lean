/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.SplitColumns
import DirectFlaggedSchur.ColumnSaturation

/-! # Comparing letters across a short and a tall column -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D A : Finset (Cell m w)}

private theorem tall_letter_outside_strict_rows (Z : Finset (Fin n))
    (hA : A ⊆ tall D Z.card) {U : ↥(short D Z.card) → Fin n} (hU : Semistandard U)
    (hUZ : ∀ y, U y ∈ Z) {T : A → Fin n} (hT : HasLetters (tallCols D Z.card) Z T)
    {x : Cell m w} (hx : x ∈ tall D Z.card) (j : Fin w) (P : Fin m → Prop) (hPx : P x.1)
    (W : Fin n → Prop)
    (hmap : ∀ a ∈ D, a.2 = x.2 → P a.1 → (a.1, j) ∈ short D Z.card)
    (hletter : ∀ b : ↥(short D Z.card), b.val.2 = j → P b.val.1 → W (U b)) :
    ∃ z : A, z.val.2 = x.2 ∧ ¬ (P z.val.1 ∧ z.val.1 ≠ x.1) ∧ W (T z) := by
  classical
  -- The short column gives one distinct letter for each row in R.
  -- These letters cannot all occur in the tall column on R minus one row.
  let R := D.filter fun a ↦ a.2 = x.2 ∧ P a.1
  let b (a : R) : ↥(short D Z.card) :=
    ⟨(a.val.1, j), hmap a.val (mem_filter.mp a.property).1
      (mem_filter.mp a.property).2.1 (mem_filter.mp a.property).2.2⟩
  have hb : Function.Injective (U ∘ b) := by
    intro a a' he
    have h := hU.strictColumns.eq_of_col (x := b a) (y := b a') rfl he
    exact Subtype.ext (Prod.ext (congrArg (fun y ↦ y.val.1) h)
      ((mem_filter.mp a.property).2.1.trans (mem_filter.mp a'.property).2.1.symm))
  let C := univ.filter fun z : A ↦ z.val ∈ R.erase x
  have hsmall : (C.image T).card < (univ.image (U ∘ b)).card := by
    rw [card_image_of_injective _ hb, card_univ, Fintype.card_coe]
    have hxR : x ∈ R := mem_filter.mpr ⟨(mem_filter.mp hx).1, rfl, hPx⟩
    refine card_image_le.trans_lt (lt_of_le_of_lt ?_ (card_erase_lt_of_mem hxR))
    exact card_le_card_of_injOn Subtype.val (fun _ hz ↦ (mem_filter.mp hz).2)
      Subtype.val_injective.injOn
  obtain ⟨i, hi, hmiss⟩ := Finset.not_subset.mp (mt card_le_card hsmall.not_ge)
  obtain ⟨a, _, rfl⟩ := mem_image.mp hi
  obtain ⟨z, hz, he⟩ := hT x.2 (mem_filter.mp hx).2 _ (hUZ (b a))
  refine ⟨z, hz, ?_, he.symm ▸ hletter (b a) rfl (mem_filter.mp a.property).2.2⟩
  rintro ⟨hp, hne⟩
  apply hmiss
  have hzR : z.val ∈ R := mem_filter.mpr ⟨(mem_filter.mp (hA z.property)).1, hz, hp⟩
  exact mem_image.mpr ⟨z, mem_filter.mpr ⟨mem_univ _,
    mem_erase.mpr ⟨fun h ↦ hne (congrArg Prod.fst h), hzR⟩⟩, he⟩

/-- A short-column cell southeast of a tall cell has a weakly smaller
tall-column letter at or below the tall cell's row. -/
theorem tall_below_of_le (hD : Skew D) (Z : Finset (Fin n)) (hA : A ⊆ tall D Z.card)
    {U : ↥(short D Z.card) → Fin n} (hU : Semistandard U) (hUZ : ∀ y, U y ∈ Z)
    {T : A → Fin n} (hT : HasLetters (tallCols D Z.card) Z T)
    {x : Cell m w} {y : ↥(short D Z.card)} (hx : x ∈ tall D Z.card) (hxy : x ≤ y.val) :
    ∃ z : A, z.val.2 = x.2 ∧ x.1 ≤ z.val.1 ∧ T z ≤ U y := by
  have hy := mem_filter.mp y.property
  have hmap (a : Cell m w) (ha : a ∈ D) (hc : a.2 = x.2) (hr : a.1 ≤ x.1) :
      (a.1, y.val.2) ∈ short D Z.card :=
    mem_filter.mpr ⟨hD a ha y.val hy.1 (a.1, y.val.2)
      ⟨le_rfl, hc.trans_le hxy.2⟩ ⟨hr.trans hxy.1, le_rfl⟩, hy.2⟩
  have hletter (b : ↥(short D Z.card)) (hc : b.val.2 = y.val.2) (hr : b.val.1 ≤ x.1) :
      U b ≤ U y := (hU.strictColumns.col_le_iff hc).mpr (hr.trans hxy.1)
  obtain ⟨z, hz, hr, hW⟩ := tall_letter_outside_strict_rows Z hA hU hUZ hT hx y.val.2
    (fun r ↦ r ≤ x.1) le_rfl (fun a ↦ a ≤ U y) hmap hletter
  refine ⟨z, hz, ?_, hW⟩
  exact le_of_not_gt fun hlt ↦ hr ⟨hlt.le, hlt.ne⟩

/-- A short-column cell northwest of a tall cell has a weakly larger
tall-column letter at or above the tall cell's row. -/
theorem tall_above_of_le (hD : Skew D) (Z : Finset (Fin n)) (hA : A ⊆ tall D Z.card)
    {U : ↥(short D Z.card) → Fin n} (hU : Semistandard U) (hUZ : ∀ y, U y ∈ Z)
    {T : A → Fin n} (hT : HasLetters (tallCols D Z.card) Z T)
    {x : Cell m w} {y : ↥(short D Z.card)} (hx : x ∈ tall D Z.card) (hyx : y.val ≤ x) :
    ∃ z : A, z.val.2 = x.2 ∧ z.val.1 ≤ x.1 ∧ U y ≤ T z := by
  have hy := mem_filter.mp y.property
  have hmap (a : Cell m w) (ha : a ∈ D) (hc : a.2 = x.2) (hr : x.1 ≤ a.1) :
      (a.1, y.val.2) ∈ short D Z.card :=
    mem_filter.mpr ⟨hD y.val hy.1 a ha (a.1, y.val.2)
      ⟨hyx.1.trans hr, le_rfl⟩ ⟨le_rfl, hyx.2.trans_eq hc.symm⟩, hy.2⟩
  have hletter (b : ↥(short D Z.card)) (hc : b.val.2 = y.val.2) (hr : x.1 ≤ b.val.1) :
      U y ≤ U b := (hU.strictColumns.col_le_iff hc.symm).mpr (hyx.1.trans hr)
  obtain ⟨z, hz, hr, hW⟩ := tall_letter_outside_strict_rows Z hA hU hUZ hT hx y.val.2
    (fun r ↦ x.1 ≤ r) le_rfl (fun a ↦ U y ≤ a) hmap hletter
  refine ⟨z, hz, ?_, hW⟩
  exact le_of_not_gt fun hlt ↦ hr ⟨hlt.le, hlt.ne.symm⟩

end FlaggedSkewSchur
