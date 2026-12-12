/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.FamilyExchange
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation
import Mathlib.Tactic.ByContra

/-! # Capacity witnesses for forced full columns -/

public section

namespace FlaggedSkewSchur

variable {J : Type} {n : ℕ}

/-- A content fits when its letters can be placed in columns of the given capacities. -/
@[expose] def Fits [Fintype J] (H : J → ℕ) (u : Fin n →₀ ℕ) : Prop :=
  ∃ X : J → Finset (Fin n), (∀ j, (X j).card ≤ H j) ∧ columnContent X = u

private def transferStep (X : J → Finset (Fin n)) (a b : J) : Prop :=
  ∃ z, z ∈ X a ∧ z ∉ X b

section Paths

variable [DecidableEq J]

/-- A transfer path with no repeated columns. -/
private inductive TransferPath (X : J → Finset (Fin n)) : J → J → Finset J → Prop
  | single (a : J) : TransferPath X a a {a}
  | cons {a b c : J} {S : Finset J} (ha : a ∉ S) (hab : transferStep X a b)
      (hbc : TransferPath X b c S) : TransferPath X a c (insert a S)

private theorem path_start_mem {X : J → Finset (Fin n)} {a b : J} {S : Finset J}
    (h : TransferPath X a b S) : a ∈ S := by
  cases h <;> simp

private theorem path_suffix {X : J → Finset (Fin n)} {a b r : J} {S : Finset J}
    (h : TransferPath X a b S) : r ∈ S → ∃ T, TransferPath X r b T := by
  induction h with
  | single a =>
    intro hr
    obtain rfl := Finset.mem_singleton.mp hr
    exact ⟨_, .single _⟩
  | cons ha hab hbc ih =>
    intro hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact ⟨_, .cons ha hab hbc⟩
    · exact ih hr

private theorem reachable_path (X : J → Finset (Fin n)) {a b : J}
    (h : Relation.ReflTransGen (transferStep X) a b) : ∃ S, TransferPath X a b S := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨_, .single _⟩
  | @head a c hac _ ih =>
    obtain ⟨S, hS⟩ := ih
    by_cases ha : a ∈ S
    · exact path_suffix hS ha
    · exact ⟨_, .cons ha hac hS⟩

private def moveLetter (Y : J → Finset (Fin n)) (a b : J) (z : Fin n) : J → Finset (Fin n) :=
  Function.update (Function.update Y a ((Y a).erase z)) b (insert z (Y b))

variable [Fintype J]

omit [DecidableEq J] in
private theorem sum_eq_of_pair {M : Type*} [AddCommMonoid M] (F G : J → M) {a b : J}
    (hab : a ≠ b) (hfix : ∀ j, j ≠ a → j ≠ b → F j = G j)
    (hpair : F a + F b = G a + G b) : ∑ j, F j = ∑ j, G j := by
  classical
  let S := (Finset.univ.erase a).erase b
  have hsplit (f : J → M) : (∑ j, f j) = (∑ j ∈ S, f j) + (f a + f b) := by
    calc
      (∑ j, f j) = (∑ j ∈ Finset.univ.erase a, f j) + f a :=
        (Finset.sum_erase_add _ _ (Finset.mem_univ a)).symm
      _ = _ := by
        rw [← Finset.sum_erase_add _ f (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
        change (∑ j ∈ S, f j) + f b + f a = (∑ j ∈ S, f j) + (f a + f b)
        ac_rfl
  rw [hsplit F, hsplit G, hpair]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact hfix j (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj)

private theorem columnContent_moveLetter (Y : J → Finset (Fin n)) {a b : J} (hab : a ≠ b)
    {z : Fin n} (hza : z ∈ Y a) (hzb : z ∉ Y b) :
    columnContent (moveLetter Y a b z) = columnContent Y := by
  let c (U : Finset (Fin n)) : Fin n →₀ ℕ := ∑ x ∈ U, Finsupp.single x 1
  change (∑ j, c (moveLetter Y a b z j)) = ∑ j, c (Y j)
  apply sum_eq_of_pair _ _ hab
  · intro j hja hjb
    simp only [moveLetter, Function.update_of_ne hjb, Function.update_of_ne hja]
  · simp only [moveLetter, Function.update_of_ne hab, Function.update_self]
    have he : c ((Y a).erase z) + Finsupp.single z 1 = c (Y a) := Finset.sum_erase_add _ _ hza
    have hins : c (insert z (Y b)) = Finsupp.single z 1 + c (Y b) := Finset.sum_insert hzb
    rw [hins, ← add_assoc, he]

/-- Transferring along the path leaves its initial column with a vacancy and changes
no column outside the path. -/
private theorem vacancy_along_path (H : J → ℕ) {X : J → Finset (Fin n)}
    {a b : J} {S : Finset J} (h : TransferPath X a b S) :
    (∀ j, (X j).card ≤ H j) → (X b).card < H b →
    ∃ Y : J → Finset (Fin n),
      (∀ j, (Y j).card ≤ H j) ∧ columnContent Y = columnContent X ∧
        (Y a).card < H a ∧ Y a ⊆ X a ∧ ∀ j ∉ S, Y j = X j := by
  induction h with
  | single a =>
    intro hX hv
    exact ⟨X, hX, rfl, hv, fun _ hz ↦ hz, fun _ _ ↦ rfl⟩
  | @cons a b c S ha hab hbc ih =>
    intro hX hv
    obtain ⟨Y, hY, hCnt, hbV, hbSub, hYeq⟩ := ih hX hv
    obtain ⟨z, hza, hzb⟩ := hab
    have habNe : a ≠ b := fun he ↦ ha (he.symm ▸ path_start_mem hbc)
    have haY : Y a = X a := hYeq a ha
    have hzaY : z ∈ Y a := haY.symm ▸ hza
    have hzbY : z ∉ Y b := fun hz ↦ hzb (hbSub hz)
    let Z := moveLetter Y a b z
    have hZa : Z a = (Y a).erase z := by
      simp only [Z, moveLetter, Function.update_of_ne habNe, Function.update_self]
    have hZb : Z b = insert z (Y b) := by
      simp only [Z, moveLetter, Function.update_self]
    have hZeq (j : J) (hja : j ≠ a) (hjb : j ≠ b) : Z j = Y j := by
      simp only [Z, moveLetter, Function.update_of_ne hjb, Function.update_of_ne hja]
    have haV : (Z a).card < H a := by
      rw [hZa, Finset.card_erase_of_mem hzaY]
      have hpos := Finset.card_pos.mpr ⟨z, hzaY⟩
      have hle := hY a
      lia
    refine ⟨Z, ?_, (columnContent_moveLetter Y habNe hzaY hzbY).trans hCnt, haV, ?_, ?_⟩
    · intro j
      by_cases hja : j = a
      · subst j
        exact haV.le
      by_cases hjb : j = b
      · subst j
        rw [hZb, Finset.card_insert_of_notMem hzbY]
        exact hbV
      · rw [hZeq j hja hjb]
        exact hY j
    · rw [hZa, haY]
      exact Finset.erase_subset _ _
    · intro j hj
      have hja : j ≠ a := fun he ↦ hj (he.symm ▸ Finset.mem_insert_self a S)
      have hjS : j ∉ S := fun hmem ↦ hj (Finset.mem_insert_of_mem hmem)
      have hjb : j ≠ b := fun he ↦ hjS (he.symm ▸ path_start_mem hbc)
      exact (hZeq j hja hjb).trans (hYeq j hjS)

end Paths

variable [Fintype J]

/-- If every placement of a fitting content fills column `i`, a set of letters
that saturates its total capacity contains at least `H i` letters. -/
theorem vacancy (H : J → ℕ) (u : Fin n →₀ ℕ) (i : J) (h : Fits H u)
    (hf : ∀ X : J → Finset (Fin n), (∀ j, (X j).card ≤ H j) →
      columnContent X = u → (X i).card = H i) :
    ∃ Z : Finset (Fin n), H i ≤ Z.card ∧ (∑ z ∈ Z, u z) = ∑ j, min Z.card (H j) := by
  classical
  obtain ⟨X, hX, hu⟩ := h
  let R := Relation.ReflTransGen (transferStep X) i
  let Z := Finset.univ.filter fun z ↦ ∃ j, R j ∧ z ∈ X j
  have hfull (j : J) (hj : R j) : (X j).card = H j := by
    by_contra hn
    obtain ⟨S, hp⟩ := reachable_path X hj
    obtain ⟨Y, hY, hCnt, hV, _, _⟩ := vacancy_along_path H hp hX (lt_of_le_of_ne (hX j) hn)
    exact hV.ne (hf Y hY (hCnt.trans hu))
  have hXsub (j : J) (hj : R j) : X j ⊆ Z := fun z hz ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ z, j, hj, hz⟩
  have hZsub (j : J) (hj : ¬ R j) : Z ⊆ X j := by
    intro z hz
    obtain ⟨q, hq, hzq⟩ := (Finset.mem_filter.mp hz).2
    by_contra hnot
    exact hj (hq.tail ⟨z, hzq, hnot⟩)
  have hcount (j : J) : (Z.filter fun z ↦ z ∈ X j).card = min Z.card (H j) := by
    by_cases hj : R j
    · have hEq : Z.filter (fun z ↦ z ∈ X j) = X j := by
        ext z
        exact Finset.mem_filter.trans (and_iff_right_of_imp fun hz ↦ hXsub j hj hz)
      have hle : H j ≤ Z.card := (hfull j hj) ▸ Finset.card_le_card (hXsub j hj)
      rw [hEq, hfull j hj, min_eq_right hle]
    · have hle : Z.card ≤ H j := (Finset.card_le_card (hZsub j hj)).trans (hX j)
      rw [Finset.filter_eq_self.mpr (hZsub j hj), min_eq_left hle]
  refine ⟨Z, ?_, ?_⟩
  · rw [← hfull i Relation.ReflTransGen.refl]
    exact Finset.card_le_card (hXsub i Relation.ReflTransGen.refl)
  · rw [← hu]
    simp only [columnContent_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, hcount j]

end FlaggedSkewSchur
