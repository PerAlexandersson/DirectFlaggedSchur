/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Collision
public import DirectFlaggedSchur.ExcessLetter
import DirectFlaggedSchur.OneBlocks
import Mathlib.Tactic.ByContra

/-! # Two excess cells in a one-letter diagram -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w : ℕ} {D : Finset (Cell m w)}

private theorem survives {x y u : Cell m w} (he : excess D = 2)
    (hx : x ∈ D) (hy : y ∈ D.erase x) (hs : Strip ((D.erase x).erase y)) (hu : u ∈ D) :
    ∃ r ∈ (D.erase x).erase y, r.2 = u.2 := by
  apply (mem_image (f := Prod.snd)).mp
  rw [(strip_erase_iff D x y hx (mem_of_mem_erase hy) (mem_erase.mp hy).1.symm he).mp hs]
  exact mem_image_of_mem _ hu

private theorem seconds_crowded (he : excess D = 2) (p : Corner D)
    (h : (seconds p).Nonempty) : Crowded D p.val.2 := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨hm, _, _, hs⟩ := (mem_seconds p y).mp hy
  obtain ⟨r, hr, hc⟩ := survives he p.property.1 hm hs p.property.1
  obtain ⟨hne, hrD⟩ := mem_erase.mp (mem_of_mem_erase hr)
  exact ⟨r, hrD, hne, hc⟩

private theorem seconds_unique (he : excess D = 2) (p : Corner D) :
    (seconds p).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro y hy z hz
  obtain ⟨hm, ha, _, hs⟩ := (mem_seconds p y).mp hy
  obtain ⟨_, hb, _, ht⟩ := (mem_seconds p z).mp hz
  obtain ⟨r, hr, hc⟩ := survives he p.property.1 hm hs (mem_of_mem_erase hm)
  by_contra hne
  have hrz : r ≠ z := by
    rintro rfl
    exact hne (extreme_same _ ha hb hc.symm)
  exact (mem_erase.mp hr).1 (ht _ (mem_erase.mpr ⟨hrz, mem_of_mem_erase hr⟩)
    _ (mem_erase.mpr ⟨hne, hm⟩) hc)

/-- Two deletions must preserve every column. In a crowded column with both
corners, repeating a corner has the same count as deleting both ends. -/
theorem oneBound_of_excess_two (D : Finset (Cell m w)) (hD : Skew D) (he : excess D = 2) :
    OneBound D := by
  apply oneBound_of_crowded D he (seconds_unique he) (seconds_crowded he)
  intro p q hne hc hp
  have hxq : p.val.2 ≠ q.val.2 := by
    obtain ⟨r, hr, hn, hrx⟩ := hp
    intro h
    have hl := p.property.before hr hrx.symm
    rw [h] at hl
    exact hn ((opposite_extreme hne hc hr hl).trans h.symm)
  have hq := mem_erase.mpr ⟨hxq.symm, q.property.1⟩
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨hm, ha, _, hs⟩ := (mem_seconds p y).mp hy
    refine ⟨hxq, ?_⟩
    by_cases hcy : y.2 = q.val.2.2
    · exact hs.swap_erase hq hcy
    -- Swap the first deletion from p to q. Then y would start the unique
    -- vertical pair, although p still precedes it.
    obtain ⟨r, hr, hry⟩ := survives he p.property.1 hm hs (mem_of_mem_erase hm)
    have hq' := mem_erase.mpr ⟨fun e ↦ hcy (congrArg Prod.snd e.symm), q.property.1⟩
    rw [erase_right_comm] at hs
    have ht := hs.swap_erase hq' hc
    rw [erase_right_comm] at ht
    have hy' := mem_erase.mpr ⟨fun e ↦ hcy (congrArg Prod.snd e), mem_of_mem_erase hm⟩
    have hr' := mem_erase.mpr ⟨fun e ↦ hcy (hry.symm.trans (congrArg Prod.snd e)),
      mem_of_mem_erase (mem_of_mem_erase hr)⟩
    have hext := Extreme.of_pair (hD.erase_extreme q.property) hy' hr'
      (ha.before (mem_of_mem_erase hr) hry.symm) (mem_erase.mp hr).1.symm hry.symm ht
    exact ((mem_erase.mp hm).1
      (hext.2 _ (mem_erase.mpr ⟨hxq, p.property.1⟩) (second_after hy)).symm).elim
  rintro ⟨_, hs⟩
  obtain ⟨y, hy, hcy⟩ := survives he p.property.1 hq hs p.property.1
  have hm := mem_of_mem_erase hy
  -- After the first deletion, y and the opposite corner form the only pair.
  have ht := hs.swap_erase hm (hcy.trans hc).symm
  have hyq := (Before.flip (distinct_sides hne hc) q.val.2 y).mp
    (q.property.before (mem_of_mem_erase hm) (hcy.trans hc).symm)
  have ha := Extreme.of_pair (hD.erase_extreme p.property) hm hq hyq
    (mem_erase.mp hy).1 (hcy.trans hc) ht
  refine ⟨y, (mem_seconds p y).mpr ⟨hm, ha, ?_, ht⟩⟩
  exact fun h ↦ (mem_erase.mp hm).1 (extreme_same _ h p.property hcy)

end FlaggedSkewSchur
