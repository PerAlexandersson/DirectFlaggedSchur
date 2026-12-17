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

/-- Restricting to whole columns preserves the height of every retained column. -/
theorem height_filter_columns (D : Finset (Cell m w)) (P : Fin w → Prop) [DecidablePred P]
    (j : Fin w) : height (D.filter fun x ↦ P x.2) j = if P j then height D j else 0 := by
  have he : (D.filter fun x ↦ P x.2).filter (·.2 = j) =
      if P j then D.filter (·.2 = j) else ∅ := by
    ext x
    split <;> simp only [mem_filter, notMem_empty] <;> grind
  unfold height
  rw [he]
  split <;> rfl

theorem Tight.short_sum (ht : Tight D γ Z) :
    (∑ z ∈ Z, γ z) = (short D Z.card).card + Z.card * (tallCols D Z.card).card := by
  rw [ht, ← sum_height, mul_comm, tallCols, ← smul_eq_mul, ← sum_const, sum_filter,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [short, height_filter_columns D (fun k ↦ height D k ≤ Z.card)]
  split_ifs <;> grind

/-- The prescribed tall content accounts for all letters except one per short cell. -/
theorem Tight.sum_tallContent (ht : Tight D γ Z) :
    (short D Z.card).card + (∑ i, tallContent D γ Z i) = ∑ i, γ i := by
  rw [← sum_add_sum_compl Z, ← sum_add_sum_compl Z γ, ht.short_sum]
  have hs : ∑ i ∈ Z, tallContent D γ Z i = Z.card * (tallCols D Z.card).card := by
    rw [sum_congr rfl (show ∀ z ∈ Z, tallContent D γ Z z = (tallCols D Z.card).card from
      fun _ hz ↦ ite_eq_left hz), sum_const, smul_eq_mul]
  have he : ∑ i ∈ Zᶜ, tallContent D γ Z i = ∑ i ∈ Zᶜ, γ i :=
    sum_congr rfl fun i hi ↦ ite_eq_right (mem_compl.mp hi)
  rw [hs, he, add_assoc]

theorem Tight.tall_degree (ht : Tight D γ Z) (hγ : (∑ i, γ i) + 2 = D.card) :
    (∑ i, tallContent D γ Z i) + 2 = (tall D Z.card).card := by
  have hc := card_union_of_disjoint (short_disjoint_tall D Z.card)
  rw [short_union_tall] at hc
  rw [← ht.sum_tallContent] at hγ
  lia

end FlaggedSkewSchur
