/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Cells
import DirectFlaggedSchur.Collision
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.ByContra

/-! # The one-letter inequality for horizontal strips -/

public section

namespace FlaggedSkewSchur

open Finset Matrix

variable {m w : ℕ} {D : Finset (Cell m w)}

private def singletonRow (D : Finset (Cell m w)) (x : Cell m w) : Prop :=
  ∀ y ∈ D, y.1 = x.1 → y = x

private theorem strip_subset {S : Finset (Cell m w)} (h : Strip D) (hS : S ⊆ D) : Strip S :=
  fun x hx y hy ↦ h x (hS hx) y (hS hy)

private theorem row_eq_of_le (hD : Skew D) (hs : Strip D) {x y : Cell m w}
    (hx : x ∈ D) (hy : y ∈ D) (hxy : x ≤ y) : x.1 = y.1 := by
  have hz : (x.1, y.2) ∈ D := hD x hx y hy _ ⟨le_rfl, hxy.2⟩ ⟨hxy.1, le_rfl⟩
  have he : (x.1, y.2) = y := hs _ hz y hy rfl
  have hf := congrArg (fun a : Cell m w ↦ a.1) he
  exact hf

private theorem row_eq_of_order (hD : Skew D) (hs : Strip D) (inner : Bool)
    {x y : Cell m w} (hx : x ∈ D) (hy : y ∈ D)
    (hxy : if inner then x ≤ y else y ≤ x) : x.1 = y.1 := by
  cases inner
  · exact (row_eq_of_le hD hs hy hx hxy).symm
  · exact row_eq_of_le hD hs hx hy hxy

private def columnOrder (inner : Bool) (x : Cell m w) : Fin w :=
  if inner then x.2 else x.2.rev

private theorem order_iff (inner : Bool) {x y : Cell m w} (hr : x.1 = y.1) :
    (if inner then x ≤ y else y ≤ x) ↔ columnOrder inner x ≤ columnOrder inner y := by
  cases inner <;> simp [columnOrder, Prod.le_def, hr]

private theorem eq_of_columns (inner : Bool) {x y : Cell m w} (hr : x.1 = y.1)
    (hc : columnOrder inner x = columnOrder inner y) : x = y := by
  apply le_antisymm
  · cases inner
    · exact ⟨hr.le, Fin.rev_le_rev.mp hc.ge⟩
    · exact ⟨hr.le, hc.le⟩
  · cases inner
    · exact ⟨hr.ge, Fin.rev_le_rev.mp hc.le⟩
    · exact ⟨hr.ge, hc.ge⟩

private theorem seconds_same_row (hD : Skew D) (hs : Strip D) (p : Corner D)
    {y : Cell m w} (hy : y ∈ seconds p) : y.1 = p.val.2.1 := by
  obtain ⟨hy, hnew, hold, _⟩ := (mem_seconds p y).mp hy
  have hyD := (mem_erase.mp hy).2
  by_contra hn
  apply hold
  refine ⟨hyD, fun x hx hxy ↦ hnew.2 x (mem_erase.mpr ⟨?_, hx⟩) hxy⟩
  intro he
  subst x
  exact hn ((row_eq_of_order hD hs p.val.1 hx hyD hxy).symm)

open scoped Classical in
private theorem seconds_card (hD : Skew D) (hs : Strip D) (p : Corner D) :
    (seconds p).card = if singletonRow D p.val.2 then 0 else 1 := by
  by_cases hsingle : singletonRow D p.val.2
  · rw [ite_eq_left hsingle, card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    have he := mem_erase.mp ((mem_seconds p y).mp hy).1
    exact he.1 (hsingle y he.2 (seconds_same_row hD hs p hy))
  rw [ite_eq_right hsingle]
  apply le_antisymm
  · apply card_le_one.mpr
    intro x hx y hy
    have hr := (seconds_same_row hD hs p hx).trans (seconds_same_row hD hs p hy).symm
    rcases le_total (columnOrder p.val.1 x) (columnOrder p.val.1 y) with hxy | hyx
    · exact ((mem_seconds p y).mp hy).2.1.2 x ((mem_seconds p x).mp hx).1
        ((order_iff _ hr).mpr hxy)
    · exact (((mem_seconds p x).mp hx).2.1.2 y ((mem_seconds p y).mp hy).1
        ((order_iff _ hr.symm).mpr hyx)).symm
  apply card_pos.mpr
  let row := (D.erase p.val.2).filter fun y ↦ y.1 = p.val.2.1
  have hn : row.Nonempty := by
    by_contra hn
    apply hsingle
    intro y hy hr
    by_contra hne
    exact hn ⟨y, mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hy⟩, hr⟩⟩
  obtain ⟨y, hy, hmin⟩ := row.exists_min_image (columnOrder p.val.1) hn
  obtain ⟨hye, hr⟩ := mem_filter.mp hy
  have hyD := (mem_erase.mp hye).2
  refine ⟨y, (mem_seconds p y).mpr ⟨hye, ⟨hye, ?_⟩, ?_, ?_⟩⟩
  · intro x hx hxy
    have hrow := row_eq_of_order hD hs p.val.1 (mem_erase.mp hx).2 hyD hxy
    have hxrow : x ∈ row := mem_filter.mpr ⟨hx, hrow.trans hr⟩
    exact eq_of_columns _ hrow (le_antisymm ((order_iff _ hrow).mp hxy) (hmin x hxrow))
  · intro he
    apply (mem_erase.mp hye).1
    rcases le_total (columnOrder p.val.1 y) (columnOrder p.val.1 p.val.2) with h | h
    · exact p.property.2 y hyD ((order_iff _ hr).mpr h)
    · exact (he.2 p.val.2 p.property.1 ((order_iff _ hr.symm).mpr h)).symm
  · exact strip_subset hs ((erase_subset _ _).trans (erase_subset _ _))

private theorem singletonRow_of_extremes {x : Cell m w}
    (hmin : Extreme D true x) (hmax : Extreme D false x) : singletonRow D x := by
  intro y hy hr
  rcases le_total y.2 x.2 with h | h
  · exact hmin.2 y hy ⟨hr.le, h⟩
  · exact hmax.2 y hy ⟨hr.ge, h⟩

private theorem singletonRow_of_shared (p q : Corner D) (h : p ≠ q)
    (he : p.val.2 = q.val.2) : singletonRow D p.val.2 := by
  have hkind : p.val.1 ≠ q.val.1 := fun hk ↦ h (Subtype.ext (Prod.ext hk he))
  cases hp : p.val.1 <;> cases hq : q.val.1
  · exact (hkind (hp.trans hq.symm)).elim
  · exact singletonRow_of_extremes (he.symm ▸ hq ▸ q.property) (hp ▸ p.property)
  · exact singletonRow_of_extremes (hp ▸ p.property) (he.symm ▸ hq ▸ q.property)
  · exact (hkind (hp.trans hq.symm)).elim

/-- For a horizontal strip the only deficient blocks of the one-letter matrix
are the two corner indices of each singleton row. -/
theorem oneBound_of_strip (D : Finset (Cell m w)) (hD : Skew D) (hs : Strip D) : OneBound D := by
  classical
  let B (a : Cell m w) (i : OneIndex D) : ℝ := match i with
    | none => 0
    | some p => if p.val.2 = a ∧ singletonRow D a then 1 else 0
  have hb (p q : Corner D) : (∑ a, B a (some p) * B a (some q)) =
      if p.val.2 = q.val.2 ∧ singletonRow D p.val.2 then 1 else 0 := by
    rw [Finset.sum_eq_single p.val.2]
    · by_cases he : p.val.2 = q.val.2
      · by_cases hsingle : singletonRow D p.val.2 <;> simp [B, ← he, hsingle]
      · simp [B, he, Ne.symm he]
    · intro a _ ha
      simp [B, Ne.symm ha]
    · simp
  have hM : oneMatrix D = vecMulVec (1 : OneIndex D → ℝ) 1 -
      ∑ a, vecMulVec (B a) (B a) := by
    apply Matrix.ext
    intro i j
    simp only [oneMatrix, Matrix.of_apply, Matrix.sub_apply, Matrix.sum_apply,
      vecMulVec_apply, Pi.one_apply, one_mul]
    cases i with
    | none =>
      cases j with
      | none => simp [oneEntry, hs, B]
      | some q =>
        have hq := strip_subset hs (erase_subset q.val.2 D)
        simp [oneEntry, hq, B]
    | some p =>
      cases j with
      | none =>
        have hp := strip_subset hs (erase_subset p.val.2 D)
        simp [oneEntry, hp, B]
      | some q =>
        rw [hb]
        by_cases he : p = q
        · subst q
          by_cases hsingle : singletonRow D p.val.2
          · simp [oneEntry, seconds_card hD hs, hsingle]
          · simp [oneEntry, seconds_card hD hs, hsingle]
        · by_cases hcell : p.val.2 = q.val.2
          · have hsingle := singletonRow_of_shared q p (Ne.symm he) hcell.symm
            simp [oneEntry, he, hcell, hsingle]
          · have hstrip : Strip ((D.erase p.val.2).erase q.val.2) :=
              strip_subset hs ((erase_subset _ _).trans (erase_subset _ _))
            simp [oneEntry, he, hcell, hstrip]
  intro x y hx
  rw [hM] at hx ⊢
  exact reverse_cauchy_schwarz_sub_outer_products 1 B x y hx

end FlaggedSkewSchur
