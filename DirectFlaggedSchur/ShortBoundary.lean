/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.ShortComparison
public import DirectFlaggedSchur.SplitCounts

/-! # Newly exposed corners after retaining the tall columns -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D : Finset (Cell m w)}

/-- A corner whose column is tall remains a corner on the tall diagram. -/
@[expose] def tallCorner (Z : Finset (Fin n)) (p : Corner D) (hp : p.val.2 ∈ tall D Z.card) :
    Corner (tall D Z.card) :=
  ⟨p.val, hp, fun z hz ↦ p.property.2 z (mem_tall.mp hz).1⟩

@[simp] theorem tallCorner_val (Z : Finset (Fin n)) (p : Corner D)
    (hp : p.val.2 ∈ tall D Z.card) : (tallCorner Z p hp).val = p.val := by rfl

/-- Removing the short columns creates no new corners. If y is on the
inner side of x, its column contains a copy of every row in the column
of x. The same argument applies on the outer side. -/
theorem Extreme.of_tall (hD : Skew D) {d : ℕ} {b : Bool} {x : Cell m w}
    (hx : Extreme (tall D d) b x) : Extreme D b x := by
  obtain ⟨hxD, ht⟩ := mem_tall.mp hx.1
  refine ⟨hxD, fun y hy hxy ↦ hx.2 y (mem_tall.mpr ⟨hy, ht.trans_le ?_⟩) hxy⟩
  unfold height
  apply card_le_card_of_injOn (fun z : Cell m w ↦ (z.1, y.2))
  · intro z hz
    obtain ⟨hzD, hzc⟩ := mem_filter.mp hz
    have hzT := mem_tall.mpr ⟨hzD, hzc.symm ▸ ht⟩
    refine mem_filter.mpr ⟨?_, rfl⟩
    cases b
    · change x ≤ y at hxy
      have hr : z.1 ≤ x.1 := le_of_not_gt fun h ↦ h.ne
        (congrArg Prod.fst (hx.2 z hzT (show x ≤ z from ⟨h.le, hzc.ge⟩))).symm
      exact hD z hzD y hy _ ⟨le_rfl, hzc.trans_le hxy.2⟩ ⟨hr.trans hxy.1, le_rfl⟩
    · change y ≤ x at hxy
      have hr : x.1 ≤ z.1 := le_of_not_gt fun h ↦ h.ne
        (congrArg Prod.fst (hx.2 z hzT (show z ≤ x from ⟨h.le, hzc.le⟩)))
      exact hD y hy z hzD _ ⟨hxy.1.trans hr, le_rfl⟩ ⟨le_rfl, hxy.2.trans_eq hzc.symm⟩
  · intro a ha b hb hab
    exact Prod.ext (Prod.mk.inj hab).1 ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)

/-- Precisely the corner indices in the retained columns survive, with their
original inner or outer designation. -/
@[expose] def tallCornerEquiv (hD : Skew D) (Z : Finset (Fin n)) :
    {p : Corner D // p.val.2 ∈ tall D Z.card} ≃ Corner (tall D Z.card) where
  toFun p := tallCorner Z p.val p.property
  invFun p := ⟨⟨p.val, p.property.of_tall hD⟩, p.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem mem_newlyExposed_iff {S : Finset (Cell m w)} (p : Corner S)
    (y : Cell m w) : y ∈ newlyExposed p ↔ y ∈ S.erase p.val.2 ∧
      Extreme (S.erase p.val.2) p.val.1 y ∧ ¬ Extreme S p.val.1 y := by
  classical
  exact mem_filter

/-- A newly exposed cell in a tall column remains newly exposed after
restricting to tall columns. -/
theorem newlyExposed_tallCorner_of_mem (Z : Finset (Fin n)) (p : Corner D)
    (hp : p.val.2 ∈ tall D Z.card) {y : Cell m w} (hy : y ∈ newlyExposed p)
    (hyTall : y ∈ tall D Z.card) : y ∈ newlyExposed (tallCorner Z p hp) := by
  obtain ⟨hyD, hyE, hyN⟩ := (mem_newlyExposed_iff p y).mp hy
  have hyB : y ∈ (tall D Z.card).erase p.val.2 := mem_erase.mpr ⟨(mem_erase.mp hyD).1, hyTall⟩
  apply (mem_newlyExposed_iff (tallCorner Z p hp) y).mpr
  change y ∈ (tall D Z.card).erase p.val.2 ∧
    Extreme ((tall D Z.card).erase p.val.2) p.val.1 y ∧ ¬ Extreme (tall D Z.card) p.val.1 y
  refine ⟨hyB, ⟨hyB, ?_⟩, ?_⟩
  · intro z hz hzy
    obtain ⟨hzp, hzTall⟩ := mem_erase.mp hz
    exact hyE.2 z (mem_erase.mpr ⟨hzp, (mem_tall.mp hzTall).1⟩) hzy
  · intro he
    apply hyN
    refine ⟨(mem_erase.mp hyD).2, ?_⟩
    intro z hz hzy
    by_cases hzp : z = p.val.2
    · exact he.2 z (hzp.symm ▸ hp) hzy
    · exact hyE.2 z (mem_erase.mpr ⟨hzp, hz⟩) hzy

/-- If the short letters come from the tight set and every tall column still
contains those letters, the newly exposed tall corner also occurs in the full diagram. -/
theorem mem_newlyExposed_of_tallCorner (hD : Skew D) (Z : Finset (Fin n)) (p : Corner D)
    (hp : p.val.2 ∈ tall D Z.card) {y : Cell m w}
    (hy : y ∈ newlyExposed (tallCorner Z p hp))
    {U : ↥(short D Z.card) → Fin n} (hU : Semistandard U) (hUZ : ∀ x, U x ∈ Z)
    {T : ↥(((tall D Z.card).erase p.val.2).erase y) → Fin n}
    (hT : HasLetters (tallCols D Z.card) Z T) :
    y ∈ newlyExposed p := by
  let B := (tall D Z.card).erase p.val.2
  let A := B.erase y
  have hA : A ⊆ tall D Z.card := (erase_subset y B).trans (erase_subset p.val.2 _)
  have hy' : y ∈ B ∧ Extreme B p.val.1 y ∧ ¬ Extreme (tall D Z.card) p.val.1 y :=
    (mem_newlyExposed_iff (tallCorner Z p hp) y).mp hy
  obtain ⟨hyB, hyE, hyN⟩ := hy'
  have hyTall : y ∈ tall D Z.card := mem_of_mem_erase hyB
  have hyD : y ∈ D.erase p.val.2 :=
    mem_erase.mpr ⟨(mem_erase.mp hyB).1, (mem_tall.mp hyTall).1⟩
  apply (mem_newlyExposed_iff p y).mpr
  refine ⟨hyD, ⟨hyD, ?_⟩, ?_⟩
  · have hnot (a : A) (ha : if p.val.1 then a.val ≤ y else y ≤ a.val) : False := by
      obtain ⟨hne, haB⟩ := mem_erase.mp a.property
      exact hne (hyE.2 a.val haB ha)
    intro z hz hzy
    obtain ⟨hzp, hzD⟩ := mem_erase.mp hz
    by_cases hzTall : z ∈ tall D Z.card
    · exact hyE.2 z (mem_erase.mpr ⟨hzp, hzTall⟩) hzy
    have hzShort : z ∈ short D Z.card :=
      mem_short.mpr ⟨hzD, le_of_not_gt fun h ↦ hzTall (mem_tall.mpr ⟨hzD, h⟩)⟩
    let b : ↥(short D Z.card) := ⟨z, hzShort⟩
    by_cases hi : p.val.1
    · rw [ite_eq_left hi] at hzy
      obtain ⟨a, hac, har, _⟩ := tall_above_of_le hD Z hA hU hUZ hT
        (y := b) hyTall hzy
      have ha : if p.val.1 then a.val ≤ y else y ≤ a.val := by
        rw [ite_eq_left hi]
        exact ⟨har, hac.le⟩
      exact (hnot a ha).elim
    · rw [ite_eq_right hi] at hzy
      obtain ⟨a, hac, har, _⟩ := tall_below_of_le hD Z hA hU hUZ hT
        (y := b) hyTall hzy
      have ha : if p.val.1 then a.val ≤ y else y ≤ a.val := by
        rw [ite_eq_right hi]
        exact ⟨har, hac.ge⟩
      exact (hnot a ha).elim
  · intro he
    exact hyN ⟨hyTall, fun z hz ↦ he.2 z (mem_tall.mp hz).1⟩

end FlaggedSkewSchur
