/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.ColumnOrder
import Mathlib.Data.Finset.Max

/-! # Corners of selected and omitted columns -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w : ℕ} {S D : Finset (Cell m w)}

private theorem height_le_of_bottom (hD : Skew D) {x y : Cell m w}
    (hy : y ∈ D) (hxy : x ≤ y)
    (hbottom : ∀ z ∈ D, z.2 = x.2 → z.1 ≤ x.1) :
    height D x.2 ≤ height D y.2 := by
  unfold height
  apply card_le_card_of_injOn (fun z : Cell m w ↦ (z.1, y.2))
  · intro z hz
    obtain ⟨hzD, hzc⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hD z hzD y hy (z.1, y.2) ⟨le_rfl, hzc.trans_le hxy.2⟩
      ⟨(hbottom z hzD hzc).trans hxy.1, le_rfl⟩, rfl⟩
  · intro a ha b hb hab
    exact Prod.ext (Prod.mk.inj hab).1
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)

/-- In the greatest omitted column, the original bottom cell is an outer corner
of the prefix. -/
theorem outer_of_omitted (hD : Skew D) (hs : Prefix D S) (_ht : Strip (D \ S))
    {i : Fin w} (hi : i ∉ (D \ S).image Prod.snd) (hp : 0 < height D i)
    (hmax : ∀ j ∉ (D \ S).image Prod.snd, priority D j ≤ priority D i) :
    ∃ x, Extreme S false x ∧ x.2 = i := by
  have hnonempty : (D.filter fun z : Cell m w ↦ z.2 = i).Nonempty := card_pos.mp hp
  obtain ⟨x, hx, hrow⟩ :=
    (D.filter fun z : Cell m w ↦ z.2 = i).exists_max_image Prod.fst hnonempty
  obtain ⟨hxD, hxi⟩ := mem_filter.mp hx
  have hxS : x ∈ S := by
    by_contra hn
    exact hi (mem_image.mpr ⟨x, mem_sdiff.mpr ⟨hxD, hn⟩, hxi⟩)
  have hbottom (z : Cell m w) (hz : z ∈ D) (hc : z.2 = x.2) : z.1 ≤ x.1 :=
    hrow z (mem_filter.mpr ⟨hz, hc.trans hxi⟩)
  refine ⟨x, ⟨hxS, ?_⟩, hxi⟩
  intro y hy hxy
  change x ≤ y at hxy
  by_cases hc : y.2 = x.2
  · exact Prod.ext (le_antisymm (hbottom y (hs.1 hy) hc) hxy.1) hc
  have hprio : priority D i < priority D y.2 := by
    rw [← hxi]
    exact priority_lt_of_right D (height_le_of_bottom hD (hs.1 hy) hxy hbottom)
      (lt_of_le_of_ne hxy.2 (Ne.symm hc))
  have hycol : y.2 ∈ (D \ S).image Prod.snd := by
    by_contra hn
    exact (not_lt_of_ge (hmax y.2 hn)) hprio
  obtain ⟨r, hr, hrc⟩ := mem_image.mp hycol
  obtain ⟨hrD, hrS⟩ := mem_sdiff.mp hr
  have hyr : y.1 < r.1 := by
    apply lt_of_not_ge
    intro hry
    exact hrS (hs.2 r hrD y hy ⟨hry, hrc.le⟩)
  have hxr := hxy.1.trans_lt hyr
  have hz : (r.1, x.2) ∈ D :=
    hD x hxD r hrD (r.1, x.2) ⟨hxr.le, le_rfl⟩ ⟨le_rfl, hxy.2.trans_eq hrc.symm⟩
  exact (not_le_of_gt hxr (hbottom (r.1, x.2) hz rfl)).elim

/-- The strip cell in the least selected column is an inner corner of the strip. -/
theorem inner_of_selected (hD : Skew D) (hs : Prefix D S) (ht : Strip (D \ S))
    {y : Cell m w} (hy : y ∈ D \ S)
    (hmin : ∀ z ∈ D \ S, priority D y.2 ≤ priority D z.2) :
    Extreme (D \ S) true y := by
  refine ⟨hy, ?_⟩
  intro z hz hzy
  change z ≤ y at hzy
  by_cases hc : z.2 = y.2
  · exact ht z hz y hy hc
  have hbottom (a : Cell m w) (ha : a ∈ D) (hac : a.2 = z.2) : a.1 ≤ z.1 := by
    by_contra hn
    have hza : z ≤ a := ⟨(lt_of_not_ge hn).le, hac.ge⟩
    have haS : a ∉ S := fun haS ↦ (mem_sdiff.mp hz).2 (hs.2 z (mem_sdiff.mp hz).1 a haS hza)
    have he := ht a (mem_sdiff.mpr ⟨ha, haS⟩) z hz hac
    exact hn (congrArg Prod.fst he).le
  have hprio := priority_lt_of_right D (height_le_of_bottom hD (mem_sdiff.mp hy).1 hzy hbottom)
    (lt_of_le_of_ne hzy.2 hc)
  exact (not_lt_of_ge (hmin z hz) hprio).elim

end FlaggedSkewSchur
