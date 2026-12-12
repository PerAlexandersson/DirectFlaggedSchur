/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Marked
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Set.Monotone

/-! # Positivity and support of weighted fillings -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D S : Finset (Cell m w)} {q : Factors m w}

/-- Restricting the diagram preserves admissibility at the same cuts. -/
theorem Admissible.mono (hq : Admissible D n q) (hS : S ⊆ D) : Admissible S n q := by
  intro k hk
  obtain ⟨hp, ha⟩ := hq k hk
  exact ⟨fun x hx ↦ hp x (hS hx), ha.mono hS⟩

/-- Every filling of a diagram has positive weight under admissible factors. -/
theorem fillWeight_pos (hq : Admissible D n q) (T : D → Fin n) : 0 < fillWeight q T := by
  unfold fillWeight
  refine Finset.prod_pos fun x _ ↦ Finset.prod_pos fun k hk ↦ ?_
  obtain ⟨hstart, hend⟩ := mem_Ico.mp hk
  exact (hq k (mem_Ico.mpr ⟨by lia, hend⟩)).1 x.val x.property

/-- The ordinary weighted filling sum is nonnegative. -/
theorem fillingSum_nonneg (hq : Admissible D n q) (γ : Fin n → ℕ) :
    0 ≤ fillingSum D q γ := by
  classical
  unfold fillingSum
  refine Finset.sum_nonneg fun T _ ↦ ?_
  split
  · exact (fillWeight_pos hq T).le
  · exact le_rfl

/-- Positive filling sums detect semistandard fillings of the prescribed content. -/
theorem fillingSum_pos_iff (hq : Admissible D n q) (γ : Fin n → ℕ) :
    0 < fillingSum D q γ ↔ ∃ T : D → Fin n, Semistandard T ∧ multiplicity T = γ := by
  classical
  let F (T : D → Fin n) : ℝ := if Semistandard T ∧ multiplicity T = γ then fillWeight q T else 0
  have hnonneg (T : D → Fin n) (_ : T ∈ univ) : 0 ≤ F T := by
    unfold F
    split
    · exact (fillWeight_pos hq T).le
    · exact le_rfl
  change (0 < ∑ T, F T) ↔ _
  rw [Finset.sum_pos_iff_of_nonneg hnonneg]
  constructor
  · rintro ⟨T, _, hT⟩
    refine ⟨T, ?_⟩
    by_contra ht
    simp only [F, ite_eq_right ht, lt_irrefl] at hT
  · rintro ⟨T, hT⟩
    exact ⟨T, mem_univ _, by simpa only [F, ite_eq_left hT] using fillWeight_pos hq T⟩

/-- Each cell contributes to the multiplicity of exactly one letter. -/
theorem sum_multiplicity (T : D → Fin n) : ∑ i, multiplicity T i = D.card := by
  calc
    ∑ i, multiplicity T i = (univ.filter fun x : D ↦ T x ∈ (univ : Finset (Fin n))).card :=
      sum_card_fiberwise_eq_card_filter _ _ T
    _ = D.card := by simp

/-- Content of the wrong total size has zero filling sum. -/
theorem fillingSum_eq_zero_of_sum_ne_card (hq : Admissible D n q) {γ : Fin n → ℕ}
    (hγ : (∑ i, γ i) ≠ D.card) : fillingSum D q γ = 0 := by
  refine le_antisymm (le_of_not_gt fun h ↦ ?_) (fillingSum_nonneg hq γ)
  obtain ⟨T, _, hT⟩ := (fillingSum_pos_iff hq γ).mp h
  exact hγ (hT ▸ sum_multiplicity T)

end FlaggedSkewSchur
