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

private theorem other_before {p q : Corner D} (hne : p ≠ q) (hc : p.val.2.2 = q.val.2.2)
    {y : Cell m w} (hy : y ∈ D) (hcy : q.val.2.2 = y.2) : Before p.val.1 y q.val.2 := by
  have h := q.property.before hy hcy
  have hd := distinct_sides hne hc
  generalize p.val.1 = i at hd ⊢
  generalize q.val.1 = j at hd h
  cases i <;> cases j <;> first | exact h | exact (hd rfl).elim

private theorem swap_strip {S : Finset (Cell m w)} {y q : Cell m w}
    (hs : Strip (S.erase y)) (hq : q ∈ S) (hc : y.2 = q.2) : Strip (S.erase q) := by
  by_cases he : q = y
  · exact he.symm ▸ hs
  have hq' := mem_erase.mpr ⟨he, hq⟩
  have eq (z : Cell m w) (hz : z ∈ S.erase q) (h : z.2 = y.2) : z = y := by
    by_contra hn
    exact (mem_erase.mp hz).1 (hs z (mem_erase.mpr ⟨hn, mem_of_mem_erase hz⟩) _ hq' (h.trans hc))
  intro a ha b hb hab
  by_cases hay : a = y
  · exact hay.trans (eq b hb (hab.symm.trans (congrArg Prod.snd hay))).symm
  by_cases hby : b = y
  · exact (eq a ha (hab.trans (congrArg Prod.snd hby))).trans hby.symm
  exact hs a (mem_erase.mpr ⟨hay, mem_of_mem_erase ha⟩)
    b (mem_erase.mpr ⟨hby, mem_of_mem_erase hb⟩) hab

private theorem same_column_second (hD : Skew D) (he : excess D = 2)
    {p q : Corner D} (hne : p ≠ q) (hc : p.val.2.2 = q.val.2.2)
    (hxq : p.val.2 ≠ q.val.2) {y : Cell m w} (hy : y ∈ seconds p) :
    y.2 = p.val.2.2 := by
  obtain ⟨hm, ha, _, hs⟩ := (mem_seconds p y).mp hy
  obtain ⟨r, hr, hry⟩ := survives he p.property.1 hm hs (mem_of_mem_erase hm)
  have hrD := mem_of_mem_erase (mem_of_mem_erase hr)
  have hxy : Before p.val.1 p.val.2 y := second_after hy
  have hyr := ha.before (mem_of_mem_erase hr) hry.symm
  obtain ⟨ht, htr, _⟩ := (hxy.trans hyr).box hD p.property.1 hrD
  by_contra hn
  have htne : (r.1, p.val.2.2) ≠ p.val.2 := by
    intro ht'
    have hrow := congrArg Prod.fst ht'
    exact (mem_erase.mp hr).1 (Prod.ext (hxy.fst_eq hyr hrow.symm).symm hry)
  have hty : (r.1, p.val.2.2) ≠ y :=
    fun h ↦ by have H := congrArg Prod.snd h.symm; exact hn H
  have hqy : q.val.2 ≠ y := fun h ↦ hn ((congrArg Prod.snd h.symm).trans hc.symm)
  have htq := hs _ (mem_erase.mpr ⟨hty, mem_erase.mpr ⟨htne, ht⟩⟩)
    _ (mem_erase.mpr ⟨hqy, mem_erase.mpr ⟨hxq.symm, q.property.1⟩⟩) hc
  rw [htq] at htr
  have hrq := opposite_extreme hne hc hrD htr
  exact hn (hry.symm.trans ((congrArg Prod.snd hrq).trans hc.symm))

private theorem middle_extreme (hD : Skew D) {p q : Corner D} (hne : p ≠ q)
    (hc : p.val.2.2 = q.val.2.2) (hs : Strip ((D.erase p.val.2).erase q.val.2))
    {y : Cell m w} (hy : y ∈ (D.erase p.val.2).erase q.val.2)
    (hcy : y.2 = p.val.2.2) : Extreme (D.erase p.val.2) p.val.1 y := by
  have hyD := mem_of_mem_erase (mem_of_mem_erase hy)
  have hyq := other_before hne hc hyD (hcy.trans hc).symm
  refine ⟨mem_of_mem_erase hy, ?_⟩
  intro z hz hzy
  change Before p.val.1 z y at hzy
  have hzq : z ≠ q.val.2 := by
    intro h
    rw [h] at hzy
    exact (mem_erase.mp hy).1 (opposite_extreme hne hc hyD hzy)
  have hz' := mem_erase.mpr ⟨hzq, hz⟩
  by_cases h : z.2 = p.val.2.2
  · exact hs _ hz' _ hy (h.trans hcy.symm)
  obtain ⟨ht, _⟩ := (hzy.trans hyq).box hD (mem_of_mem_erase hz) q.property.1
  have htx : (q.val.2.1, z.2) ≠ p.val.2 :=
    fun e ↦ by have H := congrArg Prod.snd e; exact h H
  have htq : (q.val.2.1, z.2) ≠ q.val.2 :=
    fun e ↦ h ((congrArg Prod.snd e).trans hc.symm)
  have hzt := hs _ hz' _ (mem_erase.mpr ⟨htq, mem_erase.mpr ⟨htx, ht⟩⟩) rfl
  have hrow := congrArg Prod.fst hzt
  exact ((mem_erase.mp hy).1 (Prod.ext (hzy.fst_eq hyq hrow) (hcy.trans hc))).elim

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
    have hcy := same_column_second hD he hne hc hxq hy
    exact ⟨hxq, swap_strip ((mem_seconds p y).mp hy).2.2.2 hq (hcy.trans hc)⟩
  rintro ⟨_, hs⟩
  obtain ⟨y, hy, hcy⟩ := survives he p.property.1 hq hs p.property.1
  have hm := mem_of_mem_erase hy
  refine ⟨y, (mem_seconds p y).mpr ⟨hm, middle_extreme hD hne hc hs hy hcy, ?_,
    swap_strip hs hm (hcy.trans hc).symm⟩⟩
  exact fun ha ↦ (mem_erase.mp hm).1 (extreme_same _ ha p.property hcy)

end FlaggedSkewSchur
