/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.SideRequests
import DirectFlaggedSchur.SingleFill

/-! # A single request across neighboring cuts -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D S : Finset (Cell m w)}

private theorem cornerOn_exists (hS : S ⊆ D) (p : Corner D) (hp : p.val.2 ∈ S) :
    ∃ z : Corner S, cornerOn S p = some z ∧ z.val = p.val := by
  have he : Extreme S p.val.1 p.val.2 :=
    ⟨hp, fun x hx h ↦ p.property.2 x (hS hx) h⟩
  exact ⟨⟨p.val, he⟩, by rw [cornerOn, dite_eq_left he], rfl⟩

private theorem cornerOn_none (p : Corner D) (hp : p.val.2 ∉ S) : cornerOn S p = none := by
  rw [cornerOn, dite_eq_right (fun h : Extreme S p.val.1 p.val.2 ↦ hp h.1)]

private theorem twice_corner_erase (hS : S ⊆ D) (q : Factors m w) (γ : Fin n → ℕ)
    (p : Corner D) (c : Corner S) (hne : p.val.1 ≠ c.val.1)
    (hc : markFactor n q c.val.1 c.val.2 = 1) :
    twice S q γ ((cornerOn S p).map Sum.inr) (some (.inr c)) =
      once (S.erase c.val.2) q γ ((cornerOn (S.erase c.val.2) p).map Sum.inr) := by
  classical
  by_cases hp : p.val.2 ∈ S
  · obtain ⟨z, hz, hzval⟩ := cornerOn_exists hS p hp
    have hzc : z ≠ c := fun he ↦
      hne (congrArg Prod.fst (hzval.symm.trans (congrArg Subtype.val he)))
    by_cases hpc : p.val.2 = c.val.2
    · have hmem : p.val.2 ∉ S.erase c.val.2 := fun h ↦ (mem_erase.mp h).1 hpc
      simp [hz, cornerOn_none p hmem, twice, once, markedMatrix, markedEntry, hzc, hzval, hpc]
    · have hmem : p.val.2 ∈ S.erase c.val.2 := mem_erase.mpr ⟨hpc, hp⟩
      obtain ⟨t, ht, htval⟩ := cornerOn_exists ((erase_subset _ _).trans hS) p hmem
      simp [hz, ht, twice, once, markedMatrix, markedEntry, hzc, hzval, htval, hpc, hc,
        erase_right_comm]
  · have hp' : p.val.2 ∉ S.erase c.val.2 := fun h ↦ hp (mem_erase.mp h).2
    rw [cornerOn_none p hp, cornerOn_none p hp']
    rfl

/-- An outer corner on the left can be erased before applying the other request. -/
theorem twice_onLeft_outer (hS : S ⊆ D) (q : Factors m w) (γ : Fin (n + 1) → ℕ)
    (c : Corner S) (hc : c.val.1 = false) (i : Request D (n + 1)) :
    twice S q (γ ∘ Fin.castSucc) (onLeft S i) (some (.inr c)) =
      once (S.erase c.val.2) q (γ ∘ Fin.castSucc) (onLeft (S.erase c.val.2) i) := by
  cases i with
  | inl a =>
    refine Fin.lastCases ?_ (fun b ↦ ?_) a
    · simp [onLeft, twice, once]
    · simp [onLeft, twice, once, markedMatrix, markedEntry, markFactor, hc]
  | inr p =>
    cases hp : p.val.1
    · simp [onLeft, hp, twice, once]
    · have hne : p.val.1 ≠ c.val.1 := by rw [hp, hc]; decide
      simp only [onLeft, hp, ite_true]
      exact twice_corner_erase hS q _ p c hne (by simp [markFactor, hc])

/-- An inner corner on the right can be moved into the prefix before
applying the other request on the right. -/
theorem twice_onRight_inner (q : Factors m w) (γ : Fin (n + 1) → ℕ)
    (c : Corner (D \ S)) (hc : c.val.1 = true) (i : Request D (n + 1)) :
    twice (D \ S) q (fun _ : Fin 1 ↦ γ (Fin.last n)) (onRight S i) (some (.inr c)) =
      rightOnce q γ (insert c.val.2 S) i := by
  cases i with
  | inl a =>
    by_cases ha : a = Fin.last n
    · simp [onRight, ha, twice, once, markedMatrix, markedEntry, rightOnce, sdiff_insert,
        markFactor_single]
    · simp [onRight, ha, twice, once, rightOnce]
  | inr p =>
    cases hp : p.val.1
    · have hne : p.val.1 ≠ c.val.1 := by rw [hp, hc]; decide
      simp only [onRight, hp, Bool.false_eq_true, ite_false, rightOnce]
      refine (twice_corner_erase sdiff_subset q _ p c hne (markFactor_single q _ _)).trans ?_
      exact congrArg (fun U : Finset (Cell m w) ↦
        once U q (fun _ : Fin 1 ↦ γ (Fin.last n)) ((cornerOn U p).map Sum.inr))
        (sdiff_insert D S c.val.2).symm
    · simp [onRight, hp, twice, once, rightOnce]

end FlaggedSkewSchur
