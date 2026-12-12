/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.RankEmpty
public import DirectFlaggedSchur.RealizePlacement
import DirectFlaggedSchur.SingleFill

/-! # The endpoint masses of the retained cut -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D : Finset (Cell m w)} {γ : Fin (n + 1) → ℕ} {q : Factors m w}

theorem top_strip (hγ : (∑ i, γ i) + 2 = D.card) (t : ↥(cutRank D γ 2)) :
    Strip (D \ t.val) ∧ (D \ t.val).card = γ (Fin.last n) := by
  obtain ⟨ht, hc⟩ := mem_cutRank.mp t.property
  have he := Nat.add_right_cancel (cut_size hγ ht.1.1 hc)
  have hi := card_image_iff.mp (le_antisymm card_image_le (he.symm ▸ ht.2.2))
  exact ⟨fun _ hx _ hy ↦ hi hx hy, he⟩

theorem top_mass (hγ : (∑ i, γ i) + 2 = D.card) (t : ↥(cutRank D γ 2)) (q : Factors m w) :
    fillingSum (D \ t.val) q (fun _ : Fin 1 ↦ γ (Fin.last n)) = 1 := by
  classical
  obtain ⟨hs, hc⟩ := top_strip hγ t
  rw [fillingSum_single _ _ _ hc.symm, ite_eq_left hs]

theorem bottom_mass_pos (hD : Skew D) (hn : 0 < n) (hq : Admissible D (n + 1) q)
    (s : ↥(cutRank D γ 0)) :
    0 < fillingSum s.val q (γ ∘ Fin.castSucc) * cutFactor n q s.val := by
  obtain ⟨hs, hc⟩ := mem_cutRank.mp s.property
  have hq' := (hq.of_le (Nat.le_succ n)).mono hs.1.1
  exact mul_pos ((fillingSum_pos_iff_fits (γ := γ ∘ Fin.castSucc)
    (hs.1.skew hD) hq' hc.symm).mpr hs.2.1) (cutFactor_pos hq hs.1.1 hn)

end FlaggedSkewSchur
