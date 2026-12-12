/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.RankCounts
import DirectFlaggedSchur.RankUp
import DirectFlaggedSchur.RankDown
import DirectFlaggedSchur.ExtremeColumn

/-! # Neighbors on the retained ranks -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D : Finset (Cell m w)} {γ : Fin (n + 1) → ℕ} {r : ℕ}

open Classical in
/-- Prefixes at relative rank `r` with feasible content on both sides. -/
@[expose] noncomputable def cutRank (D : Finset (Cell m w)) (γ : Fin (n + 1) → ℕ) (r : ℕ) :=
  (D.powersetCard ((∑ a, γ (Fin.castSucc a)) + r)).filter (Retained D γ)

theorem mem_cutRank {S : Finset (Cell m w)} :
    S ∈ cutRank D γ r ↔ Retained D γ S ∧ S.card = (∑ a, γ (Fin.castSucc a)) + r := by
  classical
  rw [cutRank, mem_filter, mem_powersetCard]
  exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨h.1.1.1, h.2⟩, h.1⟩⟩

theorem lower_neighbor (hD : Skew D) (t : ↥(cutRank D γ (r + 1))) :
    ∃ s : ↥(cutRank D γ r), s.val ⊆ t.val := by
  obtain ⟨ht, hc⟩ := mem_cutRank.mp t.property
  have hr : (∑ a, γ (Fin.castSucc a)) < t.val.card := by lia
  obtain ⟨x, hx, hmax⟩ := exists_tall_outer (ht.1.skew hD)
    (card_pos.mp (Nat.zero_le _ |>.trans_lt hr))
  refine ⟨⟨t.val.erase x, mem_cutRank.mpr ⟨ht.erase hr hx hmax, ?_⟩⟩, erase_subset _ _⟩
  rw [card_erase_of_mem hx.1]
  lia

theorem upper_neighbor (hD : Skew D) (hγ : (∑ i, γ i) + 2 = D.card) (hr : r < 2)
    (s : ↥(cutRank D γ r)) : ∃ t : ↥(cutRank D γ (r + 1)), s.val ⊆ t.val := by
  obtain ⟨hs, hc⟩ := mem_cutRank.mp s.property
  have hsize := cut_size hγ hs.1.1 hc
  have hd : γ (Fin.last n) < (D \ s.val).card := by lia
  obtain ⟨x, hx, hmax⟩ := exists_tall_inner (hs.1.complement_skew hD)
    (card_pos.mp (Nat.zero_le _ |>.trans_lt hd))
  refine ⟨⟨insert x s.val, mem_cutRank.mpr ⟨hs.insert hd hx hmax, ?_⟩⟩, subset_insert _ _⟩
  rw [card_insert_of_notMem (mem_sdiff.mp hx.1).2]
  lia

end FlaggedSkewSchur
