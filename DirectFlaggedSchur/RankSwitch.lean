/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Incidence
import Mathlib.Logic.Equiv.Basic

/-! # The switch between intermediate prefixes -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D : Finset (Cell m w)} {γ : Fin (n + 1) → ℕ}

/-- An intermediate prefix lies between the two endpoint prefixes. -/
@[expose] def RankBetween (s : ↥(cutRank D γ 0)) (t : ↥(cutRank D γ 2))
    (i : ↥(cutRank D γ 1)) : Prop := s.val ⊆ i.val ∧ i.val ⊆ t.val

private theorem between_eq_or_eq {s : ↥(cutRank D γ 0)} {t : ↥(cutRank D γ 2)}
    {i j u : ↥(cutRank D γ 1)} (hi : RankBetween s t i) (hj : RankBetween s t j)
    (hu : RankBetween s t u) (hne : i ≠ j) : u = i ∨ u = j := by
  have hs := (mem_cutRank.mp s.property).2
  have ht := (mem_cutRank.mp t.property).2
  have hcard : (t.val \ s.val).card = 2 := by
    rw [card_sdiff_of_subset (hi.1.trans hi.2)]
    lia
  obtain ⟨a, b, _, hab⟩ := card_eq_two.mp hcard
  have hrepr (v : ↥(cutRank D γ 1)) (hv : RankBetween s t v) :
      v.val = insert a s.val ∨ v.val = insert b s.val := by
    have hvc := (mem_cutRank.mp v.property).2
    have hcard' : (v.val \ s.val).card = 1 := by
      rw [card_sdiff_of_subset hv.1]
      lia
    obtain ⟨z, hz⟩ := card_eq_one.mp hcard'
    have hzv : z ∈ v.val \ s.val := hz.symm ▸ mem_singleton_self z
    have hzt : z ∈ t.val \ s.val := sdiff_subset_sdiff hv.2 Subset.rfl hzv
    rw [hab, mem_insert, mem_singleton] at hzt
    have he := sdiff_union_of_subset hv.1
    rw [hz, singleton_union] at he
    rcases hzt with rfl | rfl
    · exact Or.inl he.symm
    · exact Or.inr he.symm
  rcases hrepr i hi with he | he <;> rcases hrepr j hj with hf | hf
  · exact (hne (Subtype.ext (he.trans hf.symm))).elim
  · exact (hrepr u hu).imp (fun h ↦ Subtype.ext (h.trans he.symm))
      (fun h ↦ Subtype.ext (h.trans hf.symm))
  · exact (hrepr u hu).symm.imp (fun h ↦ Subtype.ext (h.trans he.symm))
      (fun h ↦ Subtype.ext (h.trans hf.symm))
  · exact (hne (Subtype.ext (he.trans hf.symm))).elim

private def SwitchPair (s : ↥(cutRank D γ 0)) (t : ↥(cutRank D γ 2))
    (p : ↥(cutRank D γ 1) × ↥(cutRank D γ 1)) : Prop :=
  RankBetween s t p.1 ∧ RankBetween s t p.2 ∧ p.1 ≠ p.2

/-- Swap the two intermediate prefixes if both exist, and fix all other prefixes. -/
noncomputable def rankSwitch (s : ↥(cutRank D γ 0)) (t : ↥(cutRank D γ 2)) :
    Equiv.Perm ↥(cutRank D γ 1) := by
  classical
  exact if h : ∃ p, SwitchPair s t p then
    Equiv.swap (Classical.choose h).1 (Classical.choose h).2 else Equiv.refl _

open Classical in
/-- Two distinct intermediate prefixes determine the switch. -/
theorem rankSwitch_eq_swap {s : ↥(cutRank D γ 0)} {t : ↥(cutRank D γ 2)}
    {i j : ↥(cutRank D γ 1)} (hi : RankBetween s t i) (hj : RankBetween s t j)
    (hne : i ≠ j) : rankSwitch s t = Equiv.swap i j := by
  classical
  have h : ∃ p, SwitchPair s t p := ⟨(i, j), hi, hj, hne⟩
  rw [rankSwitch, dite_eq_left h]
  let p := Classical.choose h
  have hp : SwitchPair s t p := Classical.choose_spec h
  change Equiv.swap p.1 p.2 = Equiv.swap i j
  rcases between_eq_or_eq hi hj hp.1 hne with h₁ | h₁ <;>
    rcases between_eq_or_eq hi hj hp.2.1 hne with h₂ | h₂
  · exact (hp.2.2 (h₁.trans h₂.symm)).elim
  · rw [h₁, h₂]
  · rw [h₁, h₂, Equiv.swap_comm]
  · exact (hp.2.2 (h₁.trans h₂.symm)).elim

/-- Each intermediate prefix is sent to the other when there are two. -/
theorem rankSwitch_apply_of_two {s : ↥(cutRank D γ 0)} {t : ↥(cutRank D γ 2)}
    {i j : ↥(cutRank D γ 1)} (hi : RankBetween s t i) (hj : RankBetween s t j)
    (hne : i ≠ j) : rankSwitch s t i = j := by
  classical
  rw [rankSwitch_eq_swap hi hj hne, Equiv.swap_apply_left]

/-- With at most one intermediate prefix the switch is the identity. -/
theorem rankSwitch_eq_refl_of_unique {s : ↥(cutRank D γ 0)} {t : ↥(cutRank D γ 2)}
    (i : ↥(cutRank D γ 1)) (h : ∀ j, RankBetween s t j → j = i) :
    rankSwitch s t = Equiv.refl _ := by
  classical
  have hn : ¬ ∃ p, SwitchPair s t p := by
    rintro ⟨p, hp⟩
    exact hp.2.2 ((h _ hp.1).trans (h _ hp.2.1).symm)
  rw [rankSwitch, dite_eq_right hn]

/-- The switch fixes prefixes outside the interval. -/
theorem rankSwitch_apply_of_not_between {s : ↥(cutRank D γ 0)} {t : ↥(cutRank D γ 2)}
    {i : ↥(cutRank D γ 1)} (hi : ¬ RankBetween s t i) : rankSwitch s t i = i := by
  classical
  by_cases h : ∃ p, SwitchPair s t p
  · rw [rankSwitch, dite_eq_left h]
    have hp := Classical.choose_spec h
    exact Equiv.swap_apply_of_ne_of_ne (fun he ↦ hi (he.symm ▸ hp.1))
      (fun he ↦ hi (he.symm ▸ hp.2.1))
  · simp only [rankSwitch, dite_eq_right h, Equiv.refl_apply]

/-- The switch preserves the product of the two incidence weights. -/
theorem edge_switch (s : ↥(cutRank D γ 0)) (t : ↥(cutRank D γ 2))
    (i : ↥(cutRank D γ 1)) :
    edge s (rankSwitch s t i) * edge (rankSwitch s t i) t = edge s i * edge i t := by
  classical
  by_cases hi : RankBetween s t i
  · by_cases h : ∃ j, RankBetween s t j ∧ i ≠ j
    · obtain ⟨j, hj, hne⟩ := h
      rw [rankSwitch_apply_of_two hi hj hne]
      simp [edge, hi.1, hi.2, hj.1, hj.2]
    · have hu (j : ↥(cutRank D γ 1)) (hj : RankBetween s t j) : j = i := by
        by_contra hn
        exact h ⟨j, hj, Ne.symm hn⟩
      simp only [rankSwitch_eq_refl_of_unique i hu, Equiv.refl_apply]
  · rw [rankSwitch_apply_of_not_between hi]

end FlaggedSkewSchur
