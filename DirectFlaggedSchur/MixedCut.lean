/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.SideRequests
import DirectFlaggedSchur.SingleFill

/-! # The mixed block of a last-letter cut -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D S : Finset (Cell m w)}

private theorem left_cases {i : Request D (n + 1)} (hi : leftRequest i = 1) :
    (∃ a : Fin n, i = Sum.inl a.castSucc) ∨
      ∃ p : Corner D, i = Sum.inr p ∧ p.val.1 = true := by
  cases i with
  | inl a =>
    have hne : a ≠ Fin.last n := fun h ↦ by
      subst a
      simp [leftRequest] at hi
    obtain ⟨b, rfl⟩ := Fin.eq_castSucc_of_ne_last hne
    exact Or.inl ⟨b, rfl⟩
  | inr p =>
    exact Or.inr ⟨p, rfl, by cases h : p.val.1 <;> simp [leftRequest, h] at hi ⊢⟩

private theorem right_cases {j : Request D (n + 1)} (hj : leftRequest j = 0) :
    j = Sum.inl (Fin.last n) ∨ ∃ p : Corner D, j = Sum.inr p ∧ p.val.1 = false := by
  cases j with
  | inl a =>
    refine Or.inl (congrArg Sum.inl ?_)
    by_contra h
    simp [leftRequest, h] at hj
  | inr p =>
    exact Or.inr ⟨p, rfl, by cases h : p.val.1 <;> simp [leftRequest, h] at hj ⊢⟩

private theorem extreme_subset_iff {S : Finset (Cell m w)} (hS : S ⊆ D) (p : Corner D) :
    Extreme S p.val.1 p.val.2 ↔ p.val.2 ∈ S :=
  ⟨And.left, fun hp ↦ ⟨hp, fun y hy h ↦ p.property.2 y (hS hy) h⟩⟩

open Classical in
private theorem left_data (hp : Prefix D S) (q : Factors m w) (γ : Fin (n + 1) → ℕ)
    (i : Request D (n + 1)) (hi : leftRequest i = 1) :
    markSet i none false = ∅ ∧ addRequest γ i (Fin.last n) = γ (Fin.last n) ∧
      leftOnce q γ S i =
        if markSet i none true ⊆ S then
          cutFactor n q S * reservedSum (markSet i none true) S q
            (addRequest γ i ∘ Fin.castSucc) else 0 := by
  rcases left_cases hi with ⟨a, rfl⟩ | ⟨p, rfl, hp'⟩
  · have hcont : addRequest γ (Sum.inl a.castSucc : Request D (n + 1)) ∘ Fin.castSucc =
        (γ ∘ Fin.castSucc) + extra a := by
      funext b
      simp only [addRequest, Function.comp_apply, Pi.add_apply, extra, Fin.castSucc_inj]
    refine ⟨rfl, ?_, ?_⟩
    · simp [addRequest, extra, (Fin.castSucc_ne_last a).symm]
    · simp [leftOnce, onLeft, once, markSet, hcont, reservedSum, innerWeight]
  · have he : Extreme S true p.val.2 ↔ p.val.2 ∈ S := by
      rw [← hp']
      exact extreme_subset_iff hp.1 p
    refine ⟨by simp [markSet, hp'], rfl, ?_⟩
    by_cases hm : p.val.2 ∈ S
    · have hE := he.mpr hm
      simp [leftOnce, onLeft, hp', cornerOn, hE, once, markSet, hm, addRequest,
        reservedSum, innerWeight, sdiff_singleton_eq_erase]
    · have hE : ¬ Extreme S true p.val.2 := fun h ↦ hm (he.mp h)
      simp [leftOnce, onLeft, hp', cornerOn, hE, once, markSet, hm]

open Classical in
private theorem right_data (hp : Prefix D S) (q : Factors m w) (γ : Fin (n + 1) → ℕ)
    (j : Request D (n + 1)) (hj : leftRequest j = 0)
    (hc : (D \ S).card = γ (Fin.last n) + 1) :
    markSet j none true = ∅ ∧
      (∀ δ : Fin (n + 1) → ℕ, addRequest δ j ∘ Fin.castSucc = δ ∘ Fin.castSucc) ∧
      rightOnce q γ S j =
        if S ⊆ D \ markSet j none false then
          if Strip ((D \ markSet j none false) \ S) ∧
              ((D \ markSet j none false) \ S).card = addRequest γ j (Fin.last n) then
            1 else 0 else 0 := by
  rcases right_cases hj with rfl | ⟨p, rfl, hp'⟩
  · refine ⟨rfl, fun δ ↦ funext fun a ↦ ?_, ?_⟩
    · simp [addRequest, extra, Fin.castSucc_ne_last]
    · have hfill := fillingSum_single (D \ S) q
        ((fun _ : Fin 1 ↦ γ (Fin.last n)) + extra 0) (by simp [extra, hc])
      simp [rightOnce, onRight, once, markSet, addRequest, extra, hp.1, hc, hfill]
  · have he : Extreme (D \ S) false p.val.2 ↔ p.val.2 ∈ D \ S := by
      rw [← hp']
      exact extreme_subset_iff sdiff_subset p
    have hsub : S ⊆ D.erase p.val.2 ↔ p.val.2 ∉ S := by
      rw [← sdiff_singleton_eq_erase, subset_sdiff, disjoint_singleton_right]
      exact ⟨And.right, fun hx ↦ ⟨hp.1, hx⟩⟩
    refine ⟨by simp [markSet, hp'], fun _ ↦ rfl, ?_⟩
    by_cases hm : p.val.2 ∈ S
    · have hE : ¬ Extreme (D \ S) false p.val.2 := fun h ↦ (mem_sdiff.mp (he.mp h)).2 hm
      simp [rightOnce, onRight, hp', cornerOn, hE, once, markSet, hsub, hm,
        sdiff_singleton_eq_erase]
    · have hmem : p.val.2 ∈ D \ S := mem_sdiff.mpr ⟨p.property.1, hm⟩
      have hE := he.mpr hmem
      have hcard : ((D \ S).erase p.val.2).card = γ (Fin.last n) := by
        rw [card_erase_of_mem hmem, hc, Nat.add_sub_cancel]
      have hfill := fillingSum_single ((D \ S).erase p.val.2) q
        (fun _ : Fin 1 ↦ γ (Fin.last n)) hcard.symm
      simp [rightOnce, onRight, hp', cornerOn, hE, once, markSet, hsub, hm, addRequest,
        sdiff_singleton_eq_erase, erase_sdiff_comm, hcard, hfill, markFactor_single]

private theorem mixed_choices (i j : Request D (n + 1))
    (hi : leftRequest i = 1) (hj : leftRequest j = 0) :
    choices i j = {none} ∨
      choices i j = ∅ ∧ ∃ x ∈ markSet i none true, x ∈ markSet j none false := by
  classical
  rcases left_cases hi with ⟨a, rfl⟩ | ⟨p, rfl, hp⟩
  · cases j <;> exact Or.inl rfl
  · rcases right_cases hj with rfl | ⟨r, rfl, hr⟩
    · exact Or.inl rfl
    · have hpr : p ≠ r := fun he ↦ by
        have h := congrArg (fun p : Corner D ↦ p.val.1) he
        simp [hp, hr] at h
      by_cases he : p.val.2 = r.val.2
      · exact Or.inr ⟨by simp [choices, hpr, he], p.val.2,
          by simp [markSet, hp], by simp [markSet, hr, he]⟩
      · exact Or.inl (by simp [choices, hpr, he])

/-- A mixed cut entry is the product of the contributions of its two requests. -/
theorem cutEntry_mixed {γ : Fin (n + 1) → ℕ} (hγ : (∑ i, γ i) + 2 = D.card)
    (q : Factors m w) (s : ↥(cutRank D γ 1))
    (i j : Request D (n + 1)) (hi : leftRequest i = 1) (hj : leftRequest j = 0) :
    cutEntry q γ i j s.val = leftOnce q γ s.val i * rightOnce q γ s.val j := by
  classical
  obtain ⟨hs, hc⟩ := mem_cutRank.mp s.property
  have hc' : (D \ s.val).card = γ (Fin.last n) + 1 := by
    have hh := cut_size hγ hs.1.1 hc
    lia
  obtain ⟨hif, hilast, hleft⟩ := left_data hs.1 q γ i hi
  obtain ⟨hjt, hjcast, hright⟩ := right_data hs.1 q γ j hj hc'
  have hlast : addRequest (addRequest γ i) j (Fin.last n) =
      addRequest γ j (Fin.last n) := by
    cases j with
    | inl a =>
      change addRequest γ i (Fin.last n) + extra a (Fin.last n) =
        γ (Fin.last n) + extra a (Fin.last n)
      rw [hilast]
    | inr p => exact hilast
  rw [hleft, hright]
  rcases mixed_choices i j hi hj with hchoice | ⟨hchoice, x, hxA, hxB⟩
  · simp only [cutEntry, hchoice, sum_singleton, booked, hif, hjt, union_empty, empty_union,
      hs.1, true_and, hjcast, hlast]
    by_cases hA : markSet i none true ⊆ s.val <;>
      by_cases hB : s.val ⊆ D \ markSet j none false <;>
      simp [hA, hB, mul_ite]
  · have hx : ¬ (markSet i none true ⊆ s.val ∧ s.val ⊆ D \ markSet j none false) :=
      fun h ↦ (mem_sdiff.mp (h.2 (h.1 hxA))).2 hxB
    by_cases hA : markSet i none true ⊆ s.val
    · have hB : ¬ s.val ⊆ D \ markSet j none false := fun h ↦ hx ⟨hA, h⟩
      simp [cutEntry, hchoice, hB]
    · simp [cutEntry, hchoice, hA]

end FlaggedSkewSchur
