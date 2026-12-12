/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.SideRequests
public import DirectFlaggedSchur.Incidence
import DirectFlaggedSchur.SingleFill
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Tauto

/-! # The cut entries with two requests on the right -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D S : Finset (Cell m w)} {γ : Fin (n + 1) → ℕ}

private theorem right_letter {a : Fin (n + 1)}
    (h : leftRequest (.inl a : Request D (n + 1)) = 0) : a = Fin.last n := by
  by_contra hn
  simp [leftRequest, hn] at h

private theorem right_outer {p : Corner D}
    (h : leftRequest (.inr p : Request D (n + 1)) = 0) : p.val.1 = false := by
  cases hp : p.val.1 <;> simp [leftRequest, hp] at h ⊢

private theorem right_booked_true (i : Request D (n + 1)) (h : leftRequest i = 0)
    (y : Option (Cell m w)) : markSet i y true = ∅ := by
  cases i with
  | inl a => rfl
  | inr p => simp [markSet, right_outer h]

private theorem right_content (i : Request D (n + 1)) (h : leftRequest i = 0)
    (δ : Fin (n + 1) → ℕ) (a : Fin n) : addRequest δ i a.castSucc = δ a.castSucc := by
  cases i with
  | inl b => simp [addRequest, right_letter h, extra, Fin.castSucc_ne_last]
  | inr p => rfl

open Classical in
private theorem one_letter_indicator (R : Finset (Cell m w)) (q : Factors m w)
    (r : ℕ) : fillingSum R q (fun _ : Fin 1 ↦ r) =
      if Strip R ∧ R.card = r then 1 else 0 := by
  by_cases h : R.card = r
  · rw [fillingSum_single R q _ h.symm]
    simp [h]
  · have hq : Admissible R 1 q := by
      intro k hk
      obtain ⟨hl, hu⟩ := mem_Ico.mp hk
      lia
    rw [fillingSum_eq_zero_of_sum_ne_card hq (γ := fun _ : Fin 1 ↦ r)
      (by simpa using Ne.symm h)]
    simp [h]

private theorem cutEntry_right_sum (q : Factors m w) (s : ↥(cutRank D γ 0))
    (i j : Request D (n + 1)) (hi : leftRequest i = 0) (hj : leftRequest j = 0) :
    cutEntry q γ i j s.val = lowerMass q s * ∑ y ∈ choices i j,
      if Disjoint s.val (booked i j y false) then
        fillingSum ((D \ s.val) \ booked i j y false) q
          (fun _ : Fin 1 ↦ addRequest (addRequest γ i) j (Fin.last n))
      else 0 := by
  classical
  have hp := (mem_cutRank.mp s.property).1.1
  have he : addRequest (addRequest γ i) j ∘ Fin.castSucc = γ ∘ Fin.castSucc := by
    funext a
    exact (right_content j hj _ a).trans (right_content i hi _ a)
  rw [cutEntry, mul_sum]
  apply sum_congr rfl
  intro y _
  have hb : booked i j y true = ∅ := by
    simp [booked, right_booked_true i hi, right_booked_true j hj]
  let A := booked i j y false
  have hd : (D \ A) \ s.val = (D \ s.val) \ A := by
    ext x
    simp only [mem_sdiff]
    tauto
  change (if Prefix D s.val ∧ booked i j y true ⊆ s.val ∧ s.val ⊆ D \ A then
    if Strip ((D \ A) \ s.val) ∧ ((D \ A) \ s.val).card =
      addRequest (addRequest γ i) j (Fin.last n) then
      cutFactor n q s.val * reservedSum (booked i j y true) s.val q
        (addRequest (addRequest γ i) j ∘ Fin.castSucc) else 0 else 0) =
      lowerMass q s * if Disjoint s.val A then
        fillingSum ((D \ s.val) \ A) q
          (fun _ : Fin 1 ↦ addRequest (addRequest γ i) j (Fin.last n)) else 0
  rw [hb, he, hd]
  rw [one_letter_indicator]
  by_cases hA : Disjoint s.val A <;>
    by_cases hB : Strip ((D \ s.val) \ A) ∧ ((D \ s.val) \ A).card =
      addRequest (addRequest γ i) j (Fin.last n) <;>
    simp [hp, subset_sdiff, hp.1, hA, hB, reservedSum, innerWeight, lowerMass, mul_comm]

private theorem extreme_right_iff (hp : Prefix D S) {x y : Cell m w} :
    Extreme ((D \ S).erase x) false y ↔
      Extreme (D.erase x) false y ∧ y ∈ D \ S := by
  constructor
  · intro h
    obtain ⟨hne, hy⟩ := mem_erase.mp h.1
    obtain ⟨hyD, hyS⟩ := mem_sdiff.mp hy
    refine ⟨⟨mem_erase.mpr ⟨hne, hyD⟩, ?_⟩, hy⟩
    intro z hz hyz
    obtain ⟨hzx, hzD⟩ := mem_erase.mp hz
    exact h.2 z (mem_erase.mpr ⟨hzx, mem_sdiff.mpr ⟨hzD, fun hzS ↦
      hyS (hp.2 y hyD z hzS hyz)⟩⟩) hyz
  · rintro ⟨h, hy⟩
    refine ⟨mem_erase.mpr ⟨(mem_erase.mp h.1).1, hy⟩, fun z hz hyz ↦ ?_⟩
    obtain ⟨hne, hzR⟩ := mem_erase.mp hz
    exact h.2 z (mem_erase.mpr ⟨hne, (mem_sdiff.mp hzR).1⟩) hyz

private theorem extreme_outer_iff (hp : Prefix D S) {y : Cell m w} :
    Extreme (D \ S) false y ↔ Extreme D false y ∧ y ∈ D \ S := by
  constructor
  · intro h
    obtain ⟨hyD, hyS⟩ := mem_sdiff.mp h.1
    exact ⟨⟨hyD, fun z hz hyz ↦ h.2 z
      (mem_sdiff.mpr ⟨hz, fun hzS ↦ hyS (hp.2 y hyD z hzS hyz)⟩) hyz⟩, h.1⟩
  · rintro ⟨h, hy⟩
    exact ⟨hy, fun z hz ↦ h.2 z (mem_sdiff.mp hz).1⟩

private def rightCorner (p : Corner D) (hx : p.val.2 ∉ S) : Corner (D \ S) :=
  ⟨p.val, mem_sdiff.mpr ⟨p.property.1, hx⟩, fun z hz h ↦ p.property.2 z
    (mem_sdiff.mp hz).1 h⟩

@[simp] private theorem rightCorner_cell (p : Corner D) (hx : p.val.2 ∉ S) :
    (rightCorner p hx).val.2 = p.val.2 := rfl

private theorem onRight_corner (p : Corner D) (hp : p.val.1 = false)
    (hx : p.val.2 ∉ S) :
    onRight (n := n) S (.inr p) = some (.inr (rightCorner p hx)) := by
  classical
  have he : Extreme (D \ S) false p.val.2 := hp ▸ (rightCorner p hx).property
  simp [onRight, hp, cornerOn, he, rightCorner]

private theorem onRight_corner_none (p : Corner D) (hp : p.val.1 = false)
    (hx : p.val.2 ∈ S) : onRight (n := n) S (.inr p) = none := by
  classical
  have he : ¬ Extreme (D \ S) false p.val.2 := fun h ↦ (mem_sdiff.mp h.1).2 hx
  simp [onRight, hp, cornerOn, he]

open Classical in
private theorem exposed_right (hS : Prefix D S) (p : Corner D) (hp : p.val.1 = false)
    (hx : p.val.2 ∉ S) :
    newlyExposed (rightCorner p hx) = (newlyExposed p).filter (· ∈ D \ S) := by
  ext y
  change y ∈ ((D \ S).erase p.val.2).filter
    (fun z ↦ Extreme ((D \ S).erase p.val.2) p.val.1 z ∧ ¬ Extreme (D \ S) p.val.1 z) ↔ _
  simp only [newlyExposed, hp, mem_filter, mem_erase, mem_sdiff]
  have h₁ := extreme_right_iff (x := p.val.2) (y := y) hS
  have h₂ := extreme_outer_iff (y := y) hS
  simp only [mem_sdiff] at h₁ h₂
  tauto

private theorem add_single_const (r : ℕ) :
    (fun _ : Fin 1 ↦ r) + extra 0 = fun _ ↦ r + 1 := by
  funext a
  obtain rfl : a = 0 := Subsingleton.elim _ _
  simp [extra]

private theorem diff_two (R : Finset (Cell m w)) (x y : Cell m w) :
    R \ {x, y} = (R.erase x).erase y := by
  ext z
  simp only [mem_sdiff, mem_insert, mem_singleton, mem_erase]
  tauto

private theorem twice_none_right (q : Factors m w) (δ : Fin 1 → ℕ)
    (i : Option (Request (D \ S) 1)) : twice (D \ S) q δ i none = 0 := by
  cases i <;> rfl

/-- On the lowest retained rank, both right requests act on the one-letter complement. -/
theorem cutEntry_right (hγ : (∑ i, γ i) + 2 = D.card) (q : Factors m w)
    (s : ↥(cutRank D γ 0)) (i j : Request D (n + 1))
    (hi : leftRequest i = 0) (hj : leftRequest j = 0) :
    cutEntry q γ i j s.val = lowerMass q s * twice (D \ s.val) q
      (fun _ : Fin 1 ↦ γ (Fin.last n)) (onRight s.val i) (onRight s.val j) := by
  classical
  obtain ⟨hs, hc⟩ := mem_cutRank.mp s.property
  have hcard : (D \ s.val).card = γ (Fin.last n) + 2 := by
    simpa only [Nat.add_zero] using cut_size hγ hs.1.1 hc
  rw [cutEntry_right_sum q s i j hi hj]
  rcases i with a | p <;> rcases j with b | r
  · obtain rfl := right_letter hi
    obtain rfl := right_letter hj
    have hδ : addRequest (addRequest γ (.inl (Fin.last n) : Request D (n + 1)))
        (.inl (Fin.last n) : Request D (n + 1)) (Fin.last n) = (D \ s.val).card := by
      simpa [addRequest, extra, Nat.add_assoc] using hcard.symm
    simp [choices, booked, markSet, hδ, onRight, twice, markedMatrix, markedEntry,
      add_single_const, ← hcard]
  · obtain rfl := right_letter hi
    have hr := right_outer hj
    by_cases hx : r.val.2 ∈ s.val
    · rw [onRight_corner_none r hr hx, twice_none_right]
      simp [choices, booked, markSet, hr, hx, disjoint_singleton_right]
    · rw [onRight_corner r hr hx]
      simp [choices, booked, markSet, hr, hx, disjoint_singleton_right, onRight, twice,
        markedMatrix, markedEntry, markFactor_single, addRequest, extra, add_single_const,
        sdiff_singleton_eq_erase]
  · obtain rfl := right_letter hj
    have hp := right_outer hi
    by_cases hx : p.val.2 ∈ s.val
    · simp [choices, booked, markSet, hp, hx, disjoint_singleton_right,
        onRight_corner_none p hp hx, twice]
    · rw [onRight_corner p hp hx]
      simp [choices, booked, markSet, hp, hx, disjoint_singleton_right, onRight, twice,
        markedMatrix, markedEntry, markFactor_single, addRequest, extra, add_single_const,
        sdiff_singleton_eq_erase]
  · have hp := right_outer hi
    have hr := right_outer hj
    by_cases hpr : p = r
    · subst r
      simp only [choices, ite_true]
      rw [sum_image (Option.some_injective (Cell m w)).injOn]
      by_cases hx : p.val.2 ∈ s.val
      · simp [booked, markSet, hp, disjoint_singleton_right, hx,
          onRight_corner_none p hp hx, twice]
      · simp only [onRight_corner p hp hx, twice, Option.elim_some, markedMatrix,
          Matrix.of_apply, markedEntry, ite_true, markFactor_single, one_mul]
        rw [exposed_right hs.1 p hp hx, sum_filter]
        apply congrArg (lowerMass q s * ·)
        apply sum_congr rfl
        intro y hy
        have hyD : y ∈ D := (mem_erase.mp (mem_filter.mp hy).1).2
        simp [booked, markSet, hp, hx, disjoint_singleton_right,
          hyD, addRequest, diff_two]
    · have hcell : p.val.2 ≠ r.val.2 := by
        intro hc
        exact hpr (Subtype.ext (Prod.ext (hp.trans hr.symm) hc))
      by_cases hx : p.val.2 ∈ s.val
      · simp [choices, hpr, hcell, booked, markSet, hp, hr,
          disjoint_singleton_right, hx, onRight_corner_none p hp hx, twice]
      by_cases hy : r.val.2 ∈ s.val
      · rw [onRight_corner_none r hr hy, twice_none_right]
        simp [choices, hpr, hcell, booked, markSet, hp, hr, disjoint_singleton_right, hy]
      have hpr' : rightCorner p hx ≠ rightCorner r hy := fun h ↦
        hcell (congrArg (fun c : Corner (D \ s.val) ↦ c.val.2) h)
      simp [choices, hpr, hcell, booked, markSet, hp, hr,
        disjoint_singleton_right, hx, hy, onRight_corner p hp hx, onRight_corner r hr hy,
        twice, markedMatrix, markedEntry, hpr', markFactor_single, addRequest, diff_two]

end FlaggedSkewSchur
