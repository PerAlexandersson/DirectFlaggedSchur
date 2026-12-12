/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Prefix
import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic.ByContra

/-! # Multiplicities at the last-letter cut -/

public section

namespace FlaggedSkewSchur

open Finset

/-- The newly added cells account for the last-letter multiplicity. The other
multiplicities are those of the prefix. -/
theorem multiplicity_joinLast_iff {m w n : ℕ} {D S : Finset (Cell m w)}
    (hs : S ⊆ D) (T : S → Fin n) (γ : Fin (n + 1) → ℕ) :
    multiplicity (joinLast D T) = γ ↔
      (D \ S).card = γ (Fin.last n) ∧ multiplicity T = γ ∘ Fin.castSucc := by
  have hlast : multiplicity (joinLast D T) (Fin.last n) = (D \ S).card := by
    unfold multiplicity
    refine card_bij (fun x _ ↦ x.val) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · intro x hx
      refine mem_sdiff.mpr ⟨x.property, ?_⟩
      intro hS
      have he := (mem_filter.mp hx).2
      rw [joinLast, dite_eq_left hS] at he
      exact Fin.castSucc_ne_last _ he
    · intro x hx
      obtain ⟨hxD, hxS⟩ := mem_sdiff.mp hx
      refine ⟨⟨x, hxD⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      exact dite_eq_right hxS
  have hcast (i : Fin n) : multiplicity (joinLast D T) i.castSucc = multiplicity T i := by
    unfold multiplicity
    symm
    refine card_bij (fun x _ ↦ (⟨x.val, hs x.property⟩ : D)) ?_ ?_ ?_
    · intro x hx
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [joinLast, dite_eq_left x.property, (mem_filter.mp hx).2]
    · intro x _ y _ h
      have he := congrArg (fun z : D ↦ z.val) h
      exact Subtype.ext he
    · intro y hy
      have he := (mem_filter.mp hy).2
      have hyS : y.val ∈ S := by
        by_contra hn
        rw [joinLast, dite_eq_right hn] at he
        exact Fin.castSucc_ne_last i he.symm
      rw [joinLast, dite_eq_left hyS] at he
      exact ⟨⟨y.val, hyS⟩, mem_filter.mpr ⟨mem_univ _, Fin.castSucc_inj.mp he⟩, rfl⟩
  constructor
  · intro h
    exact ⟨hlast.symm.trans (congrFun h _),
      funext fun i ↦ (hcast i).symm.trans (congrFun h _)⟩
  · rintro ⟨h, hc⟩
    funext i
    refine Fin.lastCases (motive := fun j ↦ multiplicity (joinLast D T) j = γ j) ?_ ?_ i
    · exact hlast.trans h
    · intro j
      exact (hcast j).trans (congrFun hc j)

end FlaggedSkewSchur
