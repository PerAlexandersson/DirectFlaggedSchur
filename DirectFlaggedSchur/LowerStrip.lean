/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.NeighborCells
public import DirectFlaggedSchur.RankMass
public import DirectFlaggedSchur.RankSwitch
import DirectFlaggedSchur.CellColumns

/-! # Lower prefixes obtained by erasing outer corners -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D S : Finset (Cell m w)} {γ : Fin (n + 1) → ℕ} {q : Factors m w}

private theorem prefix_erase_outer (hs : Prefix D S) {x : Cell m w}
    (hx : Extreme S false x) : Prefix D (S.erase x) := by
  refine ⟨(erase_subset x S).trans hs.1, ?_⟩
  intro y hy z hz hyz
  obtain ⟨hzx, hzS⟩ := mem_erase.mp hz
  refine mem_erase.mpr ⟨?_, hs.2 y hy z hzS hyz⟩
  rintro rfl
  exact hzx (hx.2 z hzS hyz)

/-- An outer deletion with nonzero earlier-letter filling weight belongs to
the bottom retained rank. -/
theorem erase_mem_cutRank_zero_of_fillingSum_ne_zero (i : ↥(cutRank D γ 1))
    {y : Cell m w} (hy : Extreme i.val false y) (hq : Admissible D (n + 1) q)
    (hne : fillingSum (i.val.erase y) q (γ ∘ Fin.castSucc) ≠ 0) :
    i.val.erase y ∈ cutRank D γ 0 := by
  obtain ⟨hi, hic⟩ := mem_cutRank.mp i.property
  have hp := prefix_erase_outer hi.1 hy
  have hq' := (hq.of_le (Nat.le_succ n)).mono hp.1
  have hpos := lt_of_le_of_ne (fillingSum_nonneg hq' (γ ∘ Fin.castSucc)) (Ne.symm hne)
  obtain ⟨T, hT, hcontent⟩ := (fillingSum_pos_iff hq' _).mp hpos
  have hfit : Fits (height (i.val.erase y)) (Finsupp.equivFunOnFinite.symm (γ ∘ Fin.castSucc)) :=
    hcontent ▸ hT.fits
  have hlast := hi.2.2.trans (card_le_card
    (image_subset_image (sdiff_subset_sdiff Subset.rfl (erase_subset y i.val))))
  refine mem_cutRank.mpr ⟨⟨hp, hfit, hlast⟩, ?_⟩
  rw [card_erase_of_mem hy.1]
  lia

/-- A middle prefix is fixed exactly when its added cell cannot be removed
as an outer corner of the top prefix. -/
theorem rankSwitch_apply_eq_self_iff (s : ↥(cutRank D γ 0)) (i : ↥(cutRank D γ 1))
    (t : ↥(cutRank D γ 2)) (hsi : s.val ⊆ i.val) (hit : i.val ⊆ t.val) :
    rankSwitch s t i = i ↔ ¬ Extreme t.val false (stepCell s i hsi) := by
  let x := stepCell s i hsi
  have hxI : x ∈ i.val := stepCell_mem s i hsi
  have hxT : x ∈ t.val := hit hxI
  have hxS : x ∉ s.val := stepCell_notMem s i hsi
  obtain ⟨ht, htC⟩ := mem_cutRank.mp t.property
  have hiC := (mem_cutRank.mp i.property).2
  have hcard : (t.val.erase x).card = i.val.card := by
    rw [card_erase_of_mem hxT, htC, hiC]
    lia
  have hi : RankBetween s t i := ⟨hsi, hit⟩
  constructor
  · intro hfix hx
    have hprefix := prefix_erase_outer ht.1 hx
    have hlow : s.val ⊆ t.val.erase x := fun z hz ↦
      mem_erase.mpr ⟨fun he ↦ hxS (he ▸ hz), hit (hsi hz)⟩
    have hup := erase_subset x t.val
    have hret := retained_between (mem_cutRank.mp s.property).1 ht hprefix hlow hup
    let j : ↥(cutRank D γ 1) := ⟨t.val.erase x, mem_cutRank.mpr ⟨hret, hcard.trans hiC⟩⟩
    have hj : RankBetween s t j := ⟨hlow, hup⟩
    have hne : i ≠ j := by
      intro he
      have hxJ : x ∈ j.val := he ▸ hxI
      exact notMem_erase x t.val hxJ
    exact hne (hfix.symm.trans (rankSwitch_apply_of_two hi hj hne))
  · intro hnon
    have hu (j : ↥(cutRank D γ 1)) (hj : RankBetween s t j) : j = i := by
      obtain ⟨hjr, hjC⟩ := mem_cutRank.mp j.property
      by_contra hji
      have hxJ : x ∉ j.val := by
        intro hxj
        have hsub : i.val ⊆ j.val := by
          rw [← insert_stepCell s i hsi]
          exact insert_subset hxj hj.1
        exact hji (Subtype.ext (eq_of_subset_of_card_le hsub (hjC.trans hiC.symm).le).symm)
      have hje : j.val = t.val.erase x :=
        eq_of_subset_of_card_le (fun z hz ↦ mem_erase.mpr ⟨fun he ↦ hxJ (he ▸ hz), hj.2 hz⟩)
          (hcard.trans (hiC.trans hjC.symm)).le
      apply hnon
      refine ⟨hxT, ?_⟩
      intro z hz hxz
      by_contra hn
      have hzJ : z ∈ j.val := hje.symm ▸ mem_erase.mpr ⟨hn, hz⟩
      exact hxJ (hjr.1.2 x (ht.1.1 hxT) z hzJ hxz)
    simp only [rankSwitch_eq_refl_of_unique i hu, Equiv.refl_apply]

end FlaggedSkewSchur
