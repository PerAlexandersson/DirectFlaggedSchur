/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.RankMass
public import DirectFlaggedSchur.ColumnOrder
import DirectFlaggedSchur.StripCorners
import DirectFlaggedSchur.RankUp

/-! # Top strips and their common middle vertices -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D S : Finset (Cell m w)} {γ : Fin (n + 1) → ℕ}

@[expose] def selected (t : ↥(cutRank D γ 2)) : Finset (Fin w) :=
  (D \ t.val).image Prod.snd

theorem selected_card (hγ : (∑ i, γ i) + 2 = D.card) (t : ↥(cutRank D γ 2)) :
    (selected t).card = γ (Fin.last n) := by
  obtain ⟨hs, hc⟩ := top_strip hγ t
  exact (card_image_of_injOn (fun _ hx _ hy ↦ hs _ hx _ hy)).trans hc

private theorem top_subset (hγ : (∑ i, γ i) + 2 = D.card) (t u : ↥(cutRank D γ 2))
    (h : selected t = selected u) : u.val ⊆ t.val := by
  have ht := (mem_cutRank.mp t.property).1.1
  have hu := (mem_cutRank.mp u.property).1.1
  intro x hx
  by_contra hn
  have ha := mem_sdiff.mpr ⟨hu.1 hx, hn⟩
  have hsel : x.2 ∈ selected u := h ▸ (mem_image_of_mem Prod.snd ha : x.2 ∈ selected t)
  obtain ⟨y, hy, he⟩ := mem_image.mp hsel
  rcases le_total y.1 x.1 with hle | hle
  · exact (mem_sdiff.mp hy).2 (hu.2 y (mem_sdiff.mp hy).1 x hx ⟨hle, he.le⟩)
  · have hyt : y ∉ t.val := fun hyt ↦ hn (ht.2 x (hu.1 hx) y hyt ⟨hle, he.ge⟩)
    have hxy := (top_strip hγ t).1 x ha y (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, hyt⟩) he.symm
    exact (mem_sdiff.mp hy).2 (hxy ▸ hx)

theorem selected_injective (hγ : (∑ i, γ i) + 2 = D.card) :
    Function.Injective (selected (D := D) (γ := γ)) :=
  fun t u h ↦ Subtype.ext (Subset.antisymm (top_subset hγ u t h.symm) (top_subset hγ t u h))

theorem middle_of_outer (t : ↥(cutRank D γ 2)) {x : Cell m w} (hx : Extreme t.val false x)
    (hf : Fits (height (t.val.erase x)) (Finsupp.equivFunOnFinite.symm (γ ∘ Fin.castSucc))) :
    t.val.erase x ∈ cutRank D γ 1 := by
  obtain ⟨ht, hc⟩ := mem_cutRank.mp t.property
  have hsub := erase_subset x t.val
  refine mem_cutRank.mpr ⟨⟨⟨hsub.trans ht.1.1, ?_⟩, hf, ht.2.2.trans ?_⟩, ?_⟩
  · intro y hy z hz hyz
    obtain ⟨hne, hzS⟩ := mem_erase.mp hz
    refine mem_erase.mpr ⟨fun he ↦ hne (hx.2 z hzS ?_), ht.1.2 y hy z hzS hyz⟩
    exact he ▸ hyz
  · exact card_le_card (image_subset_image (sdiff_subset_sdiff Subset.rfl hsub))
  · rw [card_erase_of_mem hx.1, hc]
    lia

theorem top_of_minimum (hD : Skew D) (hγ : (∑ i, γ i) + 2 = D.card)
    (hm : S ∈ cutRank D γ 1) (hs : Strip (D \ S)) {y : Cell m w} (hy : y ∈ D \ S)
    (hmin : ∀ z ∈ D \ S, priority D y.2 ≤ priority D z.2) :
    insert y S ∈ cutRank D γ 2 := by
  obtain ⟨hr, hc⟩ := mem_cutRank.mp hm
  have hsize := cut_size hγ hr.1.1 hc
  have he := inner_of_selected hD hr.1 hs hy hmin
  refine mem_cutRank.mpr ⟨hr.insert (by lia) he ?_, ?_⟩
  · intro j
    have hy' : 0 < height (D \ S) y.2 := card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, rfl⟩⟩
    apply le_trans _ hy'
    apply card_le_one_iff.mpr
    intro x z hx hz
    exact hs x (mem_filter.mp hx).1 z (mem_filter.mp hz).1
      ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm)
  · rw [card_insert_of_notMem (mem_sdiff.mp hy).2, hc]

end FlaggedSkewSchur
