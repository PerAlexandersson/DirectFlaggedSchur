/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.ShortComparison
public import DirectFlaggedSchur.SplitCounts
import DirectFlaggedSchur.Collision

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

private theorem Extreme.restrict {S : Finset (Cell m w)} {b : Bool} {x : Cell m w}
    (hx : Extreme D b x) (hs : S ⊆ D) (hm : x ∈ S) : Extreme S b x :=
  ⟨hm, fun z hz ↦ hx.2 z (hs hz)⟩

/-- A newly exposed cell in a tall column remains newly exposed after
restricting to tall columns. -/
theorem newlyExposed_tallCorner_of_mem (Z : Finset (Fin n)) (p : Corner D)
    (hp : p.val.2 ∈ tall D Z.card) {y : Cell m w} (hy : y ∈ newlyExposed p)
    (hyTall : y ∈ tall D Z.card) : y ∈ newlyExposed (tallCorner Z p hp) := by
  obtain ⟨hyD, hyE, hyN⟩ := (mem_newlyExposed_iff p y).mp hy
  have hyB : y ∈ (tall D Z.card).erase p.val.2 := mem_erase.mpr ⟨(mem_erase.mp hyD).1, hyTall⟩
  apply (mem_newlyExposed_iff (tallCorner Z p hp) y).mpr
  refine ⟨hyB, hyE.restrict (erase_subset_erase _ (filter_subset _ _)) hyB, fun he ↦ ?_⟩
  apply hyN
  refine ⟨mem_of_mem_erase hyD, fun z hz hzy ↦ ?_⟩
  by_cases hzp : z = p.val.2
  · exact he.2 z (hzp.symm ▸ hp) hzy
  · exact hyE.2 z (mem_erase.mpr ⟨hzp, hz⟩) hzy

/-- After marking the first corner, the column containing the second cell
still has that cell and one cell for each tight letter. It is therefore
tall enough to apply the ordinary corner lemma again. -/
theorem newlyExposed_of_tall_letters (hD : Skew D) (Z : Finset (Fin n)) (p : Corner D)
    (hp : p.val.2 ∈ tall D Z.card) {y : Cell m w}
    (hy : y ∈ newlyExposed (tallCorner Z p hp))
    {T : ↥(((tall D Z.card).erase p.val.2).erase y) → Fin n}
    (hT : HasLetters (tallCols D Z.card) Z T) :
    y ∈ newlyExposed p := by
  obtain ⟨hyB, hyE, hyN⟩ := (mem_newlyExposed_iff (tallCorner Z p hp) y).mp hy
  have sub : (tall D Z.card).erase p.val.2 ⊆ D.erase p.val.2 :=
    erase_subset_erase _ (filter_subset _ _)
  have hyD := sub hyB
  have hyTall := mem_of_mem_erase hyB
  have room : Z.card < height (D.erase p.val.2) y.2 := by
    have h := hT.le_height (mem_filter.mp hyTall).2
    refine lt_of_le_of_lt (h.trans (height_mono (erase_subset_erase y sub) y.2)) ?_
    unfold height
    rw [filter_erase]
    exact card_erase_lt_of_mem (mem_filter.mpr ⟨hyD, rfl⟩)
  have hs : tall (D.erase p.val.2) Z.card ⊆ (tall D Z.card).erase p.val.2 := by
    intro z hz
    obtain ⟨he, ht⟩ := mem_tall.mp hz
    obtain ⟨hne, hm⟩ := mem_erase.mp he
    exact mem_erase.mpr ⟨hne, mem_tall.mpr ⟨hm,
      ht.trans_le (height_mono (erase_subset _ _) _)⟩⟩
  have h := hyE.restrict hs (mem_tall.mpr ⟨hyD, room⟩)
  exact (mem_newlyExposed_iff p y).mpr ⟨hyD, h.of_tall (hD.erase_extreme p.property),
    fun he ↦ hyN (he.restrict (filter_subset _ _) hyTall)⟩

/-- The second corner lifts independently of the short filling. -/
theorem mem_newlyExposed_of_tallCorner (hD : Skew D) (Z : Finset (Fin n)) (p : Corner D)
    (hp : p.val.2 ∈ tall D Z.card) {y : Cell m w}
    (hy : y ∈ newlyExposed (tallCorner Z p hp))
    {U : ↥(short D Z.card) → Fin n} (hU : Semistandard U) (hUZ : ∀ x, U x ∈ Z)
    {T : ↥(((tall D Z.card).erase p.val.2).erase y) → Fin n}
    (hT : HasLetters (tallCols D Z.card) Z T) :
    y ∈ newlyExposed p := by
  have _ := hU
  have _ := hUZ
  exact newlyExposed_of_tall_letters hD Z p hp hy hT

end FlaggedSkewSchur
