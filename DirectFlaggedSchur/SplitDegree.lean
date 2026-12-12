/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.SplitColumns
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # The degrees and contents of the two column factors -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D : Finset (Cell m w)} {γ : Fin n → ℕ} {Z : Finset (Fin n)}

@[simp] theorem mem_tallCols {j : Fin w} {h : ℕ} :
    j ∈ tallCols D h ↔ h < height D j := by simp [tallCols]

@[simp] theorem mem_tall {x : Cell m w} {h : ℕ} :
    x ∈ tall D h ↔ x ∈ D ∧ h < height D x.2 := by simp [tall]

@[simp] theorem mem_short {x : Cell m w} {h : ℕ} :
    x ∈ short D h ↔ x ∈ D ∧ height D x.2 ≤ h := mem_filter

theorem short_union_tall (D : Finset (Cell m w)) (h : ℕ) : short D h ∪ tall D h = D := by
  ext
  simp only [mem_union, mem_short, mem_tall]
  grind

theorem short_disjoint_tall (D : Finset (Cell m w)) (h : ℕ) : Disjoint (short D h) (tall D h) :=
  disjoint_left.mpr fun _ hx hy ↦ (mem_tall.mp hy).2.not_ge (mem_short.mp hx).2

theorem tall_card_lt (h : ℕ) (hi : ∃ i, 0 < height D i ∧ height D i ≤ h) :
    (tall D h).card < D.card := by
  obtain ⟨i, hp, hi⟩ := hi
  obtain ⟨x, hx⟩ := card_pos.mp hp
  obtain ⟨hx, hxi⟩ := mem_filter.mp hx
  refine card_lt_card ⟨filter_subset _ _, fun hs ↦ ?_⟩
  exact (mem_tall.mp (hs hx)).2.not_ge (hxi.symm ▸ hi)

theorem Tight.short_sum (ht : Tight D γ Z) :
    (∑ z ∈ Z, γ z) = (short D Z.card).card + Z.card * (tallCols D Z.card).card := by
  rw [ht, ← sum_height, mul_comm, tallCols, ← smul_eq_mul, ← sum_const, sum_filter,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hj : Z.card < height D j
  · have he : height (short D Z.card) j = 0 := by
      apply card_eq_zero.mpr
      refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
      obtain ⟨hs, he⟩ := mem_filter.mp hx
      exact hj.not_ge (he ▸ (mem_short.mp hs).2)
    simp [he, hj, min_eq_left hj.le]
  · have he : height (short D Z.card) j = height D j := by
      apply congrArg Finset.card
      ext x
      simp only [mem_filter, mem_short]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.symm ▸ le_of_not_gt hj⟩, h.2⟩⟩
    simp [he, hj, min_eq_right (le_of_not_gt hj)]

theorem Tight.tall_degree (ht : Tight D γ Z) (hγ : (∑ i, γ i) + 2 = D.card) :
    (∑ i, tallContent D γ Z i) + 2 = (tall D Z.card).card := by
  have hc := card_union_of_disjoint (short_disjoint_tall D Z.card)
  rw [short_union_tall] at hc
  have hs : ∑ i ∈ Z, tallContent D γ Z i = Z.card * (tallCols D Z.card).card := by
    calc
      _ = ∑ _i ∈ Z, (tallCols D Z.card).card :=
        sum_congr rfl fun i hi ↦ ite_eq_left hi
      _ = _ := by simp
  have he : ∑ i ∈ Zᶜ, tallContent D γ Z i = ∑ i ∈ Zᶜ, γ i :=
    sum_congr rfl fun i hi ↦ ite_eq_right (mem_compl.mp hi)
  rw [← sum_add_sum_compl Z, hs, he]
  rw [← sum_add_sum_compl Z, ht.short_sum] at hγ
  lia

end FlaggedSkewSchur
