/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Prefix
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fin.Basic

/-! # Splitting off the largest letter of a filling -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D S : Finset (Cell m w)}

private theorem joinLast_ne_last (T : S → Fin n) (x : D) :
    joinLast D T x ≠ Fin.last n ↔ x.val ∈ S := by
  by_cases hx : x.val ∈ S
  · simp [joinLast, hx]
  · simp [joinLast, hx]

/-- Every filling, before imposing row or column conditions, determines a
unique subset on which its letters belong to the smaller alphabet. -/
noncomputable def lastEquiv (D : Finset (Cell m w)) (n : ℕ) :
    (Σ S : ↥D.powerset, (↥S.val → Fin n)) ≃ (D → Fin (n + 1)) := by
  classical
  refine Equiv.ofBijective (fun p ↦ joinLast D p.2) ⟨?_, ?_⟩
  · rintro ⟨S, T⟩ ⟨S', T'⟩ h
    change joinLast D T = joinLast D T' at h
    have he : S = S' := by
      apply Subtype.ext
      ext x
      by_cases hx : x ∈ D
      · rw [← joinLast_ne_last T (⟨x, hx⟩ : D), ← joinLast_ne_last T' (⟨x, hx⟩ : D), h]
      · exact iff_of_false (fun hs ↦ hx (mem_powerset.mp S.property hs))
          (fun hs ↦ hx (mem_powerset.mp S'.property hs))
    subst S'
    have hT : T = T' := by
      funext x
      have hh := congrFun h ⟨x.val, mem_powerset.mp S.property x.property⟩
      simpa [joinLast, x.property] using hh
    subst T'
    rfl
  · intro U
    let S := D.filter fun x ↦ ∃ hx : x ∈ D, U ⟨x, hx⟩ ≠ Fin.last n
    have hs : S ⊆ D := filter_subset _ _
    let T (x : S) : Fin n :=
      ⟨(U ⟨x.val, hs x.property⟩).val, by
        obtain ⟨h, hn⟩ := (mem_filter.mp x.property).2
        exact Fin.lt_last_iff_ne_last.mpr hn⟩
    refine ⟨⟨⟨S, mem_powerset.mpr hs⟩, T⟩, ?_⟩
    change joinLast D T = U
    funext x
    by_cases h : x.val ∈ S
    · rw [joinLast, dite_eq_left h]
      exact Fin.ext rfl
    · rw [joinLast, dite_eq_right h]
      exact (of_not_not fun hn ↦ h (mem_filter.mpr ⟨x.property, x.property, hn⟩)).symm

theorem lastEquiv_apply (S : ↥D.powerset) (T : ↥S.val → Fin n) :
    lastEquiv D n ⟨S, T⟩ = joinLast D T := by rfl

end FlaggedSkewSchur
