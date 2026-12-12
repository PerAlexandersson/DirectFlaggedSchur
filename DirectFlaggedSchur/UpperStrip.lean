/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.NeighborCells
public import DirectFlaggedSchur.RankMass
public import DirectFlaggedSchur.RankSwitch
import DirectFlaggedSchur.SingleFill

/-! # Upper neighbors with a strip and fixed points of the rank switch -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D S : Finset (Cell m w)} {γ : Fin (n + 1) → ℕ}

private theorem prefix_insert_of_inner (hs : Prefix D S) {y : Cell m w}
    (hy : Extreme (D \ S) true y) : Prefix D (insert y S) := by
  refine ⟨insert_subset (mem_sdiff.mp hy.1).1 hs.1, fun a ha b hb hab ↦ ?_⟩
  rcases mem_insert.mp hb with rfl | hb
  · by_cases haS : a ∈ S
    · exact mem_insert_of_mem haS
    · exact mem_insert.mpr (Or.inl (hy.2 a (mem_sdiff.mpr ⟨ha, haS⟩) hab))
  · exact mem_insert_of_mem (hs.2 a ha b hb hab)

/-- A right corner that leaves a nonzero one-letter filling gives a retained top prefix. -/
theorem upper_of_strip_mass (hγ : (∑ i, γ i) + 2 = D.card) (q : Factors m w)
    (i : ↥(cutRank D γ 1)) {y : Cell m w} (hy : Extreme (D \ i.val) true y)
    (hn : fillingSum ((D \ i.val).erase y) q (fun _ : Fin 1 ↦ γ (Fin.last n)) ≠ 0) :
    insert y i.val ∈ cutRank D γ 2 := by
  classical
  obtain ⟨hi, hcard⟩ := mem_cutRank.mp i.property
  have hc := cut_size hγ hi.1.1 hcard
  have he : ((D \ i.val).erase y).card = γ (Fin.last n) := by
    rw [card_erase_of_mem hy.1]
    lia
  have hstrip : Strip ((D \ i.val).erase y) := by
    by_contra hb
    exact hn (by rw [fillingSum_single _ _ _ he.symm, ite_eq_right hb])
  have him : (((D \ i.val).erase y).image Prod.snd).card = ((D \ i.val).erase y).card :=
    card_image_of_injOn (fun a ha b hb hab ↦ hstrip a ha b hb hab)
  obtain ⟨X, hX, hcontent⟩ := hi.2.1
  refine mem_cutRank.mpr ⟨⟨prefix_insert_of_inner hi.1 hy,
    ⟨X, fun j ↦ (hX j).trans (height_mono (subset_insert y i.val) j), hcontent⟩, ?_⟩, ?_⟩
  · rw [sdiff_insert, him, he]
  · exact (card_insert_of_notMem (mem_sdiff.mp hy.1).2).trans (congrArg (· + 1) hcard)

/-- The switch fixes a middle prefix exactly when the upper step cannot be performed first. -/
theorem rankSwitch_eq_self_iff_not_inner (s : ↥(cutRank D γ 0)) (t : ↥(cutRank D γ 2))
    (i : ↥(cutRank D γ 1)) (hsi : s.val ⊆ i.val) (hit : i.val ⊆ t.val) :
    rankSwitch s t i = i ↔ ¬ Extreme (D \ s.val) true (stepCell i t hit) := by
  let y := stepCell i t hit
  have hyT : y ∈ t.val := stepCell_mem i t hit
  have hyI : y ∉ i.val := stepCell_notMem i t hit
  have hyS : y ∉ s.val := fun h ↦ hyI (hsi h)
  constructor
  · intro hfix hy
    have hs := (mem_cutRank.mp s.property).1
    have ht := (mem_cutRank.mp t.property).1
    have hst : insert y s.val ⊆ t.val := insert_subset hyT (hsi.trans hit)
    have hsub := subset_insert y s.val
    have hr := retained_between hs ht (prefix_insert_of_inner hs.1 hy) hsub hst
    have hc : (insert y s.val).card = (∑ a, γ (Fin.castSucc a)) + 1 := by
      rw [card_insert_of_notMem hyS, (mem_cutRank.mp s.property).2, Nat.add_zero]
    let j : ↥(cutRank D γ 1) := ⟨insert y s.val, mem_cutRank.mpr ⟨hr, hc⟩⟩
    have hij : i ≠ j := by
      intro he
      have hyJ : y ∈ j.val := mem_insert_self y s.val
      exact hyI (he.symm ▸ hyJ)
    exact hij (hfix.symm.trans (rankSwitch_apply_of_two ⟨hsi, hit⟩ ⟨hsub, hst⟩ hij))
  · intro hn
    have hu (j : ↥(cutRank D γ 1)) (hj : RankBetween s t j) : j = i := by
      let x := stepCell s j hj.1
      have hxJ : x ∈ j.val := stepCell_mem s j hj.1
      have hxS : x ∉ s.val := stepCell_notMem s j hj.1
      by_cases hxI : x ∈ i.val
      · have he := stepCell_unique s i hsi hxI hxS
        apply Subtype.ext
        calc
          j.val = insert x s.val := (insert_stepCell s j hj.1).symm
          _ = insert (stepCell s i hsi) s.val := congrArg (fun z ↦ insert z s.val) he
          _ = i.val := insert_stepCell s i hsi
      · have he := stepCell_unique i t hit (hj.2 hxJ) hxI
        exact (hn (he ▸ stepCell_inner s j hj.1)).elim
    rw [rankSwitch_eq_refl_of_unique i hu, Equiv.refl_apply]

end FlaggedSkewSchur
