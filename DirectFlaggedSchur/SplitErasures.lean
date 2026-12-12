/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.SplitFillings

/-! # Splitting the counts after one or two deletions -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D S : Finset (Cell m w)} {γ : Fin n → ℕ} {Z : Finset (Fin n)}
  {x y : Cell m w} {a : Fin n}

theorem Tight.extra (ht : Tight D γ Z) (ha : a ∉ Z) :
    Tight D (γ + extra a) Z := by
  unfold Tight at *
  rw [← ht]
  apply sum_congr rfl
  intro i hi
  simp [FlaggedSkewSchur.extra, ne_of_mem_of_not_mem hi ha]

theorem shortContent_extra (D : Finset (Cell m w)) (γ : Fin n → ℕ) (ha : a ∉ Z) :
    shortContent D (γ + extra a) Z = shortContent D γ Z := by
  funext i
  by_cases h : i ∈ Z
  · simp [shortContent, h, extra, ne_of_mem_of_not_mem h ha]
  · simp [shortContent, h]

theorem tallContent_extra (D : Finset (Cell m w)) (γ : Fin n → ℕ) (ha : a ∉ Z) :
    tallContent D (γ + extra a) Z = tallContent D γ Z + extra a := by
  funext i
  by_cases h : i ∈ Z
  · simp [tallContent, h, extra, ne_of_mem_of_not_mem h ha]
  · simp [tallContent, h]

theorem split_erase (hD : Skew D) (ht : Tight D γ Z)
    (hl : ∀ z ∈ Z, (tallCols D Z.card).card ≤ γ z)
    (hx : x ∈ tall D Z.card) (q : Factors m w) :
    fillingSum (D.erase x) q γ = fillingSum (short D Z.card) q (shortContent D γ Z) *
      fillingSum ((tall D Z.card).erase x) q (tallContent D γ Z) := by
  apply fillingSum_split hD ht hl (erase_subset _ _)
  have hn := disjoint_right.mp (short_disjoint_tall D Z.card) hx
  have he := congrArg (fun S ↦ S.erase x) (short_union_tall D Z.card).symm
  rw [erase_union_distrib, erase_eq_of_notMem hn] at he
  exact he

theorem split_erase_two (hD : Skew D) (ht : Tight D γ Z)
    (hl : ∀ z ∈ Z, (tallCols D Z.card).card ≤ γ z)
    (hx : x ∈ tall D Z.card) (hy : y ∈ tall D Z.card) (q : Factors m w) :
    fillingSum ((D.erase x).erase y) q γ =
      fillingSum (short D Z.card) q (shortContent D γ Z) *
        fillingSum (((tall D Z.card).erase x).erase y) q (tallContent D γ Z) := by
  apply fillingSum_split hD ht hl ((erase_subset _ _).trans (erase_subset _ _))
  have hn := disjoint_right.mp (short_disjoint_tall D Z.card)
  have he := congrArg (fun S ↦ (S.erase x).erase y) (short_union_tall D Z.card).symm
  rw [erase_union_distrib, erase_eq_of_notMem (hn hx), erase_union_distrib,
    erase_eq_of_notMem (hn hy)] at he
  exact he

theorem zero_of_short_missing (ht : Tight D γ Z) (hs : S ⊆ D) {q : Factors m w}
    (hq : Admissible D n q) (h : ¬ short D Z.card ⊆ S) : fillingSum S q γ = 0 := by
  have ha := hq.mono hs
  by_contra hn
  obtain ⟨T, hT, he⟩ := (fillingSum_pos_iff ha γ).mp
    (lt_of_le_of_ne (fillingSum_nonneg ha γ) (Ne.symm hn))
  exact h (tight_filling hs ht hT he.ge).2.1

end FlaggedSkewSchur
