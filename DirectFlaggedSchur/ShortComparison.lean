/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.SplitColumns
import Mathlib.Tactic.Choose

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
  let R := D.filter fun a ↦ a.2 = x.2 ∧ P a.1
  have hxR : x ∈ R := mem_filter.mpr ⟨(mem_filter.mp hx).1, rfl, hPx⟩
  let b (a : R) : ↥(short D Z.card) :=
    ⟨(a.val.1, j), hmap a.val (mem_filter.mp a.property).1
      (mem_filter.mp a.property).2.1 (mem_filter.mp a.property).2.2⟩
  have hex (a : R) : ∃ z : A, z.val.2 = x.2 ∧ T z = U (b a) :=
    hT x.2 (mem_filter.mp hx).2 (U (b a)) (hUZ (b a))
  choose g hgcol hgletter using hex
  have hgW (a : R) : W (T (g a)) := by
    rw [hgletter a]
    exact hletter (b a) rfl (mem_filter.mp a.property).2.2
  by_contra hn
  have hgR (a : R) : (g a).val ∈ R.erase x := by
    have hrow : P (g a).val.1 ∧ (g a).val.1 ≠ x.1 := by
      by_contra hr
      exact hn ⟨g a, hgcol a, hr, hgW a⟩
    have hne : (g a).val ≠ x := fun he ↦ hrow.2 (congrArg Prod.fst he)
    exact mem_erase.mpr
      ⟨hne, mem_filter.mpr ⟨(mem_filter.mp (hA (g a).property)).1, hgcol a, hrow.1⟩⟩
  let f (a : R) : ↥(R.erase x) := ⟨(g a).val, hgR a⟩
  have hf : Function.Injective f := by
    intro a a' he
    have hg : g a = g a' := Subtype.ext (congrArg (fun c : ↥(R.erase x) ↦ c.val) he)
    have hUeq : U (b a) = U (b a') :=
      (hgletter a).symm.trans ((congrArg T hg).trans (hgletter a'))
    refine Subtype.ext (Prod.ext ?_ ((mem_filter.mp a.property).2.1.trans
      (mem_filter.mp a'.property).2.1.symm))
    rcases lt_trichotomy a.val.1 a'.val.1 with hlt | heq | hgt
    · exact False.elim (((hU (b a) (b a')).2 rfl hlt).ne hUeq)
    · exact heq
    · exact False.elim (((hU (b a') (b a)).2 rfl hgt).ne hUeq.symm)
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, Fintype.card_coe] at hc
  exact (not_lt_of_ge hc) (card_erase_lt_of_mem hxR)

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
      U b ≤ U y := by
    rcases lt_or_eq_of_le (hr.trans hxy.1) with hlt | he
    · exact ((hU b y).2 hc hlt).le
    · rw [show b = y from Subtype.ext (Prod.ext he hc)]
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
      U y ≤ U b := by
    rcases lt_or_eq_of_le (hyx.1.trans hr) with hlt | he
    · exact ((hU y b).2 hc.symm hlt).le
    · rw [show y = b from Subtype.ext (Prod.ext he hc.symm)]
  obtain ⟨z, hz, hr, hW⟩ := tall_letter_outside_strict_rows Z hA hU hUZ hT hx y.val.2
    (fun r ↦ x.1 ≤ r) le_rfl (fun a ↦ U y ≤ a) hmap hletter
  refine ⟨z, hz, ?_, hW⟩
  exact le_of_not_gt fun hlt ↦ hr ⟨hlt.le, hlt.ne.symm⟩

end FlaggedSkewSchur
