/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Cells
import Mathlib.Tactic.ByContra

/-! # Column collisions and newly exposed corners -/

@[expose] public section

namespace FlaggedSkewSchur

open Finset

variable {m w : ℕ} {D : Finset (Cell m w)}

def Crowded (D : Finset (Cell m w)) (x : Cell m w) : Prop :=
  ∃ y ∈ D, y ≠ x ∧ y.2 = x.2

theorem mem_seconds (p : Corner D) (y : Cell m w) : y ∈ seconds p ↔
    y ∈ D.erase p.val.2 ∧ Extreme (D.erase p.val.2) p.val.1 y ∧
    ¬ Extreme D p.val.1 y ∧ Strip ((D.erase p.val.2).erase y) := by
  classical
  exact mem_filter

theorem extreme_same (i : Bool) {x y : Cell m w}
    (hx : Extreme D i x) (hy : Extreme D i y) (hc : x.2 = y.2) : x = y := by
  rcases le_total x.1 y.1 with h | h
  · have hxy : x ≤ y := ⟨h, hc.le⟩
    cases i
    · exact (hx.2 y hy.1 hxy).symm
    · exact hy.2 x hx.1 hxy
  · have hyx : y ≤ x := ⟨h, hc.ge⟩
    cases i
    · exact hy.2 x hx.1 hyx
    · exact (hx.2 y hy.1 hyx).symm

theorem distinct_sides {p q : Corner D} (hne : p ≠ q) (hc : p.val.2.2 = q.val.2.2) :
    p.val.1 ≠ q.val.1 := by
  intro hi
  apply hne
  apply Subtype.ext
  exact Prod.ext hi (extreme_same _ p.property (hi.symm ▸ q.property) hc)

theorem second_after {p : Corner D} {y : Cell m w} (hy : y ∈ seconds p) :
    if p.val.1 then p.val.2 ≤ y else y ≤ p.val.2 := by
  obtain ⟨hm, ha, hn, _⟩ := (mem_seconds p y).mp hy
  by_contra h
  apply hn
  refine ⟨mem_of_mem_erase hm, fun z hz hl ↦ ha.2 z (mem_erase.mpr ⟨?_, hz⟩) hl⟩
  rintro rfl
  exact h hl


/-- Compare cells starting at either end of the diagram. -/
def Before (i : Bool) (x y : Cell m w) : Prop :=
  if i then x ≤ y else y ≤ x

theorem Before.flip {i j : Bool} (hd : i ≠ j) (x y : Cell m w) :
    Before j x y ↔ Before i y x := by
  cases i <;> cases j <;> first | exact Iff.rfl | exact (hd rfl).elim

theorem Before.trans {i : Bool} {x y z : Cell m w} (h : Before i x y) (g : Before i y z) :
    Before i x z := by
  cases i
  · exact le_trans (show z ≤ y from g) h
  · exact le_trans (show x ≤ y from h) g

theorem Before.fst_eq {i : Bool} {x y z : Cell m w} (h : Before i x y)
    (g : Before i y z) (he : x.1 = z.1) : y.1 = z.1 := by
  cases i <;> simp only [Before, Bool.false_eq_true, ite_false, ite_true, Prod.le_def] at h g
  · exact le_antisymm (h.1.trans_eq he) g.1
  · exact le_antisymm g.1 (he.symm.trans_le h.1)

theorem Before.box {i : Bool} {x y : Cell m w} (h : Before i x y)
    (hs : Skew D) (hx : x ∈ D) (hy : y ∈ D) :
    (y.1, x.2) ∈ D ∧ Before i (y.1, x.2) y ∧
    (x.1, y.2) ∈ D ∧ Before i x (x.1, y.2) := by
  cases i
  · change y ≤ x at h
    exact ⟨hs y hy x hx _ ⟨le_rfl, h.2⟩ ⟨h.1, le_rfl⟩, ⟨le_rfl, h.2⟩,
      hs y hy x hx _ ⟨h.1, le_rfl⟩ ⟨le_rfl, h.2⟩, ⟨le_rfl, h.2⟩⟩
  · change x ≤ y at h
    exact ⟨hs x hx y hy _ ⟨h.1, le_rfl⟩ ⟨le_rfl, h.2⟩, ⟨le_rfl, h.2⟩,
      hs x hx y hy _ ⟨le_rfl, h.2⟩ ⟨h.1, le_rfl⟩, ⟨le_rfl, h.2⟩⟩

theorem Extreme.before {i : Bool} {x y : Cell m w} (hx : Extreme D i x)
    (hy : y ∈ D) (hc : x.2 = y.2) : Before i x y := by
  rcases le_total x.1 y.1 with h | h
  · have hl : x ≤ y := ⟨h, hc.le⟩
    cases i
    · exact (hx.2 y hy hl).le
    · exact hl
  · have hl : y ≤ x := ⟨h, hc.ge⟩
    cases i
    · exact hl
    · exact (hx.2 y hy hl).ge

/-- Erasing a minimal or maximal cell preserves order convexity. -/
theorem Skew.erase_extreme (hD : Skew D) {i : Bool} {u : Cell m w} (hu : Extreme D i u) :
    Skew (D.erase u) := by
  intro x hx y hy z hxz hzy
  obtain ⟨hxu, hxD⟩ := mem_erase.mp hx
  obtain ⟨hyu, hyD⟩ := mem_erase.mp hy
  refine mem_erase.mpr ⟨?_, hD x hxD y hyD z hxz hzy⟩
  rintro rfl
  cases i
  · exact hyu (hu.2 y hyD hzy)
  · exact hxu (hu.2 x hxD hxz)

/-- A unique vertical pair starts at a corner, in either orientation. -/
theorem Extreme.of_pair (hD : Skew D) {u v : Cell m w} (hu : u ∈ D) (hv : v ∈ D)
    {i : Bool} (h : Before i u v) (hne : u ≠ v) (hc : u.2 = v.2)
    (hs : Strip (D.erase u)) : Extreme D i u := by
  refine ⟨hu, fun y hy hyu ↦ ?_⟩
  change Before i y u at hyu
  by_contra hn
  -- A predecessor would have a second cell in its own column.
  have ht := ((hyu.trans h).box hD hy hv).1
  have htne : (v.1, y.2) ≠ u :=
    fun e ↦ hne (Prod.ext (congrArg Prod.fst e).symm hc)
  have he := hs y (mem_erase.mpr ⟨hn, hy⟩) _ (mem_erase.mpr ⟨htne, ht⟩) rfl
  have hrow := congrArg Prod.fst he
  exact hne (Prod.ext (hyu.fst_eq h hrow) hc)

theorem opposite_extreme {p q : Corner D} (hne : p ≠ q) (hc : p.val.2.2 = q.val.2.2)
    {r : Cell m w} (hr : r ∈ D) (h : Before p.val.1 q.val.2 r) : r = q.val.2 := by
  exact q.property.2 r hr ((Before.flip (distinct_sides hne hc) r q.val.2).mpr h)

/-- In a column of two cells either deletion leaves the same column counts. -/
theorem Strip.swap_erase {S : Finset (Cell m w)} {y q : Cell m w}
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

end FlaggedSkewSchur
