/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.SplitColumns
public import DirectFlaggedSchur.SortPair
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Saturation of the columns of a semistandard filling -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {S : Finset (Cell m w)} {T : S → Fin n}

private def columnLetters (T : S → Fin n) (j : Fin w) : Finset (Fin n) :=
  (univ.filter fun x : S ↦ x.val.2 = j).image T

private theorem mem_columnLetters {j : Fin w} {z : Fin n} :
    z ∈ columnLetters T j ↔ ∃ x : S, x.val.2 = j ∧ T x = z := by
  simp only [columnLetters, mem_image, mem_filter, mem_univ, true_and]

theorem Semistandard.strictColumns (h : Semistandard T) : StrictColumns T :=
  fun x y ↦ (h x y).2

/-- Within a column, comparing letters is equivalent to comparing row indices. -/
theorem StrictColumns.col_le_iff (h : StrictColumns T) {x y : S} (hc : x.val.2 = y.val.2) :
    T x ≤ T y ↔ x.val.1 ≤ y.val.1 := by
  constructor
  · exact fun he ↦ le_of_not_gt fun hlt ↦ (h y x hc.symm hlt).not_ge he
  · intro hr
    rcases hr.eq_or_lt with he | hlt
    · exact le_of_eq (congrArg T (Subtype.ext (Prod.ext he hc)))
    · exact (h x y hc hlt).le

theorem StrictColumns.eq_of_col (h : StrictColumns T) {x y : S} (hc : x.val.2 = y.val.2)
    (he : T x = T y) : x = y :=
  Subtype.ext (Prod.ext (le_antisymm ((h.col_le_iff hc).mp he.le)
    ((h.col_le_iff hc.symm).mp he.ge)) hc)

private theorem card_column (S : Finset (Cell m w)) (j : Fin w) :
    (univ.filter fun x : S ↦ x.val.2 = j).card = height S j := by
  change (S.attach.filter fun x ↦ x.val.2 = j).card = _
  rw [filter_attach (fun x : Cell m w ↦ x.2 = j) S, card_map, card_attach]
  rfl

/-- A column containing all the letters of `Z` has at least `Z.card` cells. -/
theorem HasLetters.le_height {J : Finset (Fin w)} {Z : Finset (Fin n)}
    (h : HasLetters J Z T) {j : Fin w} (hj : j ∈ J) : Z.card ≤ height S j := by
  have hs : Z ⊆ columnLetters T j := fun z hz ↦ mem_columnLetters.mpr (h j hj z hz)
  exact (card_le_card hs).trans (card_image_le.trans_eq (card_column S j))

private theorem card_columnLetters (hT : StrictColumns T) (j : Fin w) :
    (columnLetters T j).card = height S j := by
  rw [columnLetters, card_image_of_injOn]
  · exact card_column S j
  · intro x hx y hy he
    exact hT.eq_of_col
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he

private theorem card_letterColumns (hT : StrictColumns T) (z : Fin n) :
    (univ.filter fun j ↦ z ∈ columnLetters T j).card = multiplicity T z := by
  unfold multiplicity
  symm
  refine card_bij (fun x _ ↦ x.val.2) ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, mem_columnLetters.mpr ⟨x, rfl, (mem_filter.mp hx).2⟩⟩
  · intro x hx y hy hc
    exact hT.eq_of_col hc ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  · intro j hj
    obtain ⟨x, hc, he⟩ := mem_columnLetters.mp (mem_filter.mp hj).2
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, he⟩, hc⟩

private theorem columnContent_eq (h : StrictColumns T) (z : Fin n) :
    columnContent (columnLetters T) z = multiplicity T z := by
  rw [columnContent_apply]
  exact (Finset.sum_boole (R := ℕ) _ _).trans (card_letterColumns h z)

/-- If the letter set assigned to each column fits its height and contains
all its entries, strictness forces the prescribed content. -/
theorem StrictColumns.content_of_mem (h : StrictColumns T) {X : Fin w → Finset (Fin n)}
    (hX : ∀ j, (X j).card ≤ height S j) (hm : ∀ x : S, T x ∈ X x.val.2) (z : Fin n) :
    multiplicity T z = columnContent X z := by
  have he : columnLetters T = X := by
    funext j
    refine eq_of_subset_of_card_le ?_ ((hX j).trans_eq (card_columnLetters h j).symm)
    intro i hi
    obtain ⟨x, rfl, rfl⟩ := mem_columnLetters.mp hi
    exact hm x
  rw [← he, columnContent_eq h]

/-- Reading each column as a set preserves both its height and the total content. -/
theorem Semistandard.column_placement (h : Semistandard T) :
    ∃ X : Fin w → Finset (Fin n), (∀ j, (X j).card = height S j) ∧
      columnContent X = Finsupp.equivFunOnFinite.symm (multiplicity T) :=
  ⟨columnLetters T, card_columnLetters h.strictColumns,
    Finsupp.ext (columnContent_eq h.strictColumns)⟩

/-- A semistandard filling of cells in `J` exhibiting at least `J.card` copies of
each letter in `Z` has every one of those letters in each column of `J`. -/
theorem Semistandard.hasLetters {J : Finset (Fin w)} {Z : Finset (Fin n)}
    (h : Semistandard T) (hc : ∀ x : S, x.val.2 ∈ J)
    (hz : ∀ z ∈ Z, J.card ≤ multiplicity T z) : HasLetters J Z T := by
  intro j hj z hzZ
  let B := univ.filter fun j ↦ z ∈ columnLetters T j
  have hBJ : B ⊆ J := by
    intro j hmem
    obtain ⟨x, hx, _⟩ := mem_columnLetters.mp (mem_filter.mp hmem).2
    exact hx ▸ hc x
  have hcard : B.card = multiplicity T z := card_letterColumns h.strictColumns z
  have he : B = J := eq_of_subset_of_card_le hBJ ((hz z hzZ).trans_eq hcard.symm)
  have hjB : j ∈ B := he.symm ▸ hj
  exact mem_columnLetters.mp (mem_filter.mp hjB).2

/-- Each column containing a given letter contributes one to its multiplicity. -/
theorem HasLetters.le_multiplicity {J : Finset (Fin w)} {Z : Finset (Fin n)}
    (h : HasLetters J Z T) (hT : Semistandard T) {z : Fin n} (hz : z ∈ Z) :
    J.card ≤ multiplicity T z := by
  rw [← card_letterColumns hT.strictColumns z]
  apply card_le_card
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _, mem_columnLetters.mpr (h j hj z hz)⟩

/-- A semistandard filling contributes at most one copy of each letter per column. -/
theorem Semistandard.multiplicity_le {J : Finset (Fin w)} (h : Semistandard T)
    (hc : ∀ x : S, x.val.2 ∈ J) (z : Fin n) : multiplicity T z ≤ J.card := by
  rw [← card_letterColumns h.strictColumns z]
  apply card_le_card
  intro j hj
  obtain ⟨x, hx, _⟩ := mem_columnLetters.mp (mem_filter.mp hj).2
  exact hx ▸ hc x

/-- A tight set allows no excess copies of its letters. The short columns
survive in full and use only these letters, and each tall column has them all. -/
theorem tight_filling {D : Finset (Cell m w)} {γ : Fin n → ℕ} {Z : Finset (Fin n)}
    (hs : S ⊆ D) (ht : Tight D γ Z) (hT : Semistandard T) (hg : γ ≤ multiplicity T) :
    (∀ z ∈ Z, multiplicity T z = γ z) ∧ short D Z.card ⊆ S ∧
      (∀ x : S, x.val ∈ short D Z.card → T x ∈ Z) ∧
      HasLetters (tallCols D Z.card) Z T := by
  have hcontent := columnContent_eq hT.strictColumns
  obtain ⟨he, hshort, htall⟩ := tight_content (columnLetters T) (height D) γ Z
    (fun j ↦ (card_columnLetters hT.strictColumns j).le.trans (height_mono hs j))
    (fun z ↦ (hg z).trans_eq (hcontent z).symm) ht
  refine ⟨fun z hz ↦ (hcontent z).symm.trans (he z hz), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxD, hle⟩ := mem_filter.mp hx
    have hheight : height S x.2 = height D x.2 :=
      (card_columnLetters hT.strictColumns x.2).symm.trans (hshort x.2 hle).1
    have he' : (S.filter fun y ↦ y.2 = x.2) = D.filter (fun y ↦ y.2 = x.2) :=
      eq_of_subset_of_card_le (filter_subset_filter _ hs) hheight.ge
    have hxF : x ∈ S.filter (fun y ↦ y.2 = x.2) :=
      he'.symm ▸ mem_filter.mpr ⟨hxD, rfl⟩
    exact (mem_filter.mp hxF).1
  · intro x hx
    exact (hshort x.val.2 (mem_filter.mp hx).2).2 (mem_columnLetters.mpr ⟨x, rfl, rfl⟩)
  · intro j hj z hz
    exact mem_columnLetters.mp (htall j (mem_filter.mp hj).2.le hz)

end FlaggedSkewSchur
