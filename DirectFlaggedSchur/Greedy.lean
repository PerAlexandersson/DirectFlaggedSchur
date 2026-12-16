/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.SplitColumns
import DirectFlaggedSchur.StripObstruction

/-! # Column counts at a tight set of letters

At a tight set of letters, every short column is full. Every tall column
contains the whole set. We count the letters on the tall columns in any placement.
-/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D : Finset (Cell m w)} {γ : Fin n → ℕ} {z : Fin n}

/-- A tight set containing the requested letter rules out one further copy. -/
theorem Tight.no_extra {Z : Finset (Fin n)} (ht : Tight D γ Z) (hz : z ∈ Z) :
    ¬ Fits (height D) (Finsupp.equivFunOnFinite.symm γ + Finsupp.single z 1) := by
  rintro ⟨X, hX, he⟩
  have hc (i) : columnContent X i = γ i + Finsupp.single z 1 i := by
    rw [he, Finsupp.add_apply, Finsupp.coe_equivFunOnFinite_symm]
  have hle (i) : γ i ≤ columnContent X i := by rw [hc]; exact Nat.le_add_right _ _
  have h := (tight_content X _ γ Z hX hle ht).1 z hz
  simp [hc] at h

/-- Fix the columns `T` occupied by the last letter. If another copy fits,
the earlier letters still fit after reserving a position in any tallest
unselected column of positive height. -/
theorem greedy_room {γ : Fin (n + 1) → ℕ}
    (h : Fits (height D) (Finsupp.equivFunOnFinite.symm γ + Finsupp.single (Fin.last n) 1))
    (T : Finset (Fin w)) (hT : ∀ j ∈ T, 0 < height D j) (ht : γ (Fin.last n) = T.card)
    (i : Fin w) (hi : i ∉ T) (hp : 0 < height D i) (hm : ∀ j ∉ T, height D j ≤ height D i)
    (hf : Fits (fun j ↦ height D j - if j ∈ T then 1 else 0)
      (Finsupp.equivFunOnFinite.symm (γ ∘ Fin.castSucc))) :
    Fits (fun j ↦ height D j - if j ∈ insert i T then 1 else 0)
      (Finsupp.equivFunOnFinite.symm (γ ∘ Fin.castSucc)) := by
  by_contra hn
  obtain ⟨W, hw, _, he⟩ := strip_obstruction_tight (height D) T hT i hi hp hm _ hf hn
    (Finsupp.equivFunOnFinite.symm γ)
    (fun z ↦ by simp only [Finsupp.coe_equivFunOnFinite_symm, Function.comp_apply])
    (by simpa only [Finsupp.coe_equivFunOnFinite_symm] using ht)
  have htight : Tight D γ W := by
    simpa only [Tight, Finsupp.coe_equivFunOnFinite_symm] using he
  exact htight.no_extra hw h

/-- The same threshold works for every placement. Short columns are full,
and the tall columns carry every letter of the tight set, including `z`. -/
theorem Tight.placement_counts {Z : Finset (Fin n)} (ht : Tight D γ Z) (hz : z ∈ Z)
    (X : Fin w → Finset (Fin n)) (hX : ∀ j, (X j).card ≤ height D j)
    (hu : columnContent X = Finsupp.equivFunOnFinite.symm γ) :
    (∀ j, height D j ≤ Z.card → (X j).card = height D j) ∧
    (∀ j ∈ tallCols D Z.card, z ∈ X j) ∧
    ∀ i, ((tallCols D Z.card).filter fun j ↦ i ∈ X j).card =
      min (γ i) (tallCols D Z.card).card := by
  have hc (i) : columnContent X i = γ i := by rw [hu, Finsupp.coe_equivFunOnFinite_symm]
  obtain ⟨_, hs, hl⟩ := tight_content X _ γ Z hX (fun i ↦ (hc i).ge) ht
  have hall (j) (hj : j ∈ tallCols D Z.card) := hl j (le_of_lt (mem_filter.mp hj).2)
  refine ⟨fun j hj ↦ (hs j hj).1, fun j hj ↦ hall j hj hz, fun i ↦ ?_⟩
  have hcount : (univ.filter fun j ↦ i ∈ X j).card = γ i := by
    rw [← hc i, columnContent_apply, ← sum_filter, card_eq_sum_ones]
  by_cases hi : i ∈ Z
  · have hsub : tallCols D Z.card ⊆ univ.filter fun j ↦ i ∈ X j :=
      fun j hj ↦ mem_filter.mpr ⟨mem_univ _, hall j hj hi⟩
    rw [filter_eq_self.mpr (fun j hj ↦ hall j hj hi),
      min_eq_right ((card_le_card hsub).trans_eq hcount)]
  · have hsub : (univ.filter fun j ↦ i ∈ X j) ⊆ tallCols D Z.card := by
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _, lt_of_not_ge fun hle ↦ hi ((hs j hle).2
        (mem_filter.mp hj).2)⟩
    have eq : ((tallCols D Z.card).filter fun j ↦ i ∈ X j) = univ.filter fun j ↦ i ∈ X j :=
      Subset.antisymm (filter_subset_filter _ (subset_univ _))
        (fun j hj ↦ mem_filter.mpr ⟨hsub hj, (mem_filter.mp hj).2⟩)
    rw [eq, hcount, min_eq_left (hcount.ge.trans (card_le_card hsub))]

/-- If another copy of a letter will not fit, we can choose a single height
threshold for all placements. The tall columns contain exactly the truncated
multiplicities, and each of them contains the requested letter. -/
theorem greedy_counts (h : Fits (height D) (Finsupp.equivFunOnFinite.symm γ))
    (hf : ¬ Fits (height D) (Finsupp.equivFunOnFinite.symm γ + Finsupp.single z 1)) :
    ∃ Z : Finset (Fin n), Tight D γ Z ∧ z ∈ Z ∧
      ∀ X : Fin w → Finset (Fin n), (∀ j, (X j).card ≤ height D j) →
        columnContent X = Finsupp.equivFunOnFinite.symm γ →
        (∀ j, height D j ≤ Z.card → (X j).card = height D j) ∧
        (∀ j ∈ tallCols D Z.card, z ∈ X j) ∧
        ∀ i, ((tallCols D Z.card).filter fun j ↦ i ∈ X j).card =
          min (γ i) (tallCols D Z.card).card := by
  obtain ⟨Z, he, _, hZ⟩ := shortest_vacancy _ _ h
  have ht : Tight D γ Z := by simpa only [Tight, Finsupp.coe_equivFunOnFinite_symm] using he
  exact ⟨Z, ht, hZ z hf, ht.placement_counts (hZ z hf)⟩

end FlaggedSkewSchur
