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
  -- Match each short entry to the same letter in the tall column.
  -- If they all land in R away from x, this injection misses a row.
  let R := {r : Fin m // (r, x.2) ∈ D ∧ P r}
  let b (r : R) : ↥(short D Z.card) := ⟨(r.val, j), hmap _ r.property.1 rfl r.property.2⟩
  choose z hz he using fun r : R ↦ hT x.2 (mem_filter.mp hx).2 _ (hUZ (b r))
  have hw (r : R) : W (T (z r)) := by
    rw [he]
    exact hletter (b r) rfl r.property.2
  by_contra hno
  have hr (r : R) : P (z r).val.1 ∧ (z r).val.1 ≠ x.1 :=
    by_contra fun h ↦ hno ⟨z r, hz r, h, hw r⟩
  let f (r : R) : R := ⟨(z r).val.1, by
    rw [← hz r]
    exact (mem_filter.mp (hA (z r).property)).1, (hr r).1⟩
  have hf : Function.Injective f := by
    intro r s hrs
    have hzs : z r = z s := Subtype.ext (Prod.ext (congrArg Subtype.val hrs)
      ((hz r).trans (hz s).symm))
    have hbs := hU.strictColumns.eq_of_col (x := b r) (y := b s) rfl
      ((he r).symm.trans (hzs ▸ he s))
    exact Subtype.ext (congrArg (fun y ↦ y.val.1) hbs)
  obtain ⟨r, hrx⟩ := Finite.surjective_of_injective hf ⟨x.1, (mem_filter.mp hx).1, hPx⟩
  exact (hr r).2 (congrArg Subtype.val hrx)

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
