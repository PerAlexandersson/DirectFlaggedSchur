/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Finsupp.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.ByContra

/-!
# Exchange for the content of finite families

One-sided exchange in each column gives one-sided exchange for the aggregate
content. Each intermediate exchange removes an entry outside the target column.
-/

public section

namespace FlaggedSkewSchur

open scoped BigOperators

variable {J : Type} [Fintype J] {n : ℕ}

/-- Count each occurrence of a letter in a family of columns. -/
@[expose] noncomputable def columnContent (X : J → Finset (Fin n)) : Fin n →₀ ℕ :=
  ∑ s, ∑ i ∈ X s, Finsupp.single i 1

/-- A content coefficient counts the columns containing the given letter. -/
theorem columnContent_apply (X : J → Finset (Fin n)) (i : Fin n) :
    columnContent X i = ∑ s, if i ∈ X s then 1 else 0 := by
  simp only [columnContent, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hi : i ∈ X s
  · rw [ite_eq_left hi, Finset.sum_eq_single i]
    · exact Finsupp.single_eq_same
    · intro j _ hj
      exact Finsupp.single_eq_of_ne hj.symm
    · simp [hi]
  · rw [ite_eq_right hi]
    apply Finset.sum_eq_zero
    intro j hj
    exact Finsupp.single_eq_of_ne (fun he ↦ hi (he.symm ▸ hj))

/-- An update exchanges the old summand for the new summand. -/
private theorem sum_update_add_old {A M : Type} [DecidableEq J] [AddCommMonoid M]
    (Z : J → A) (s : J) (W : A) (f : J → A → M) :
    (∑ q, f q (Function.update Z s W q)) + f s (Z s) = (∑ q, f q (Z q)) + f s W := by
  have he (g : J → M) : (∑ q, g q) = (∑ q ∈ Finset.univ.erase s, g q) + g s :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ s)).symm
  have hr : (∑ q ∈ Finset.univ.erase s, f q (Function.update Z s W q)) =
      ∑ q ∈ Finset.univ.erase s, f q (Z q) := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
  rw [he (fun q ↦ f q (Function.update Z s W q)), he (fun q ↦ f q (Z q)), hr,
    Function.update_self, add_right_comm]

/-- Exchange one excess letter for a deficient letter in the total content. -/
theorem family_exchange (P : J → Finset (Fin n) → Prop)
    (h : ∀ s A B, P s A → P s B → ∀ i ∈ A, i ∉ B →
      ∃ j ∈ B, j ∉ A ∧ P s (insert j (A.erase i)))
    (X Y : J → Finset (Fin n)) (hx : ∀ s, P s (X s)) (hy : ∀ s, P s (Y s))
    (i : Fin n) (hi : columnContent Y i < columnContent X i) :
    ∃ j, columnContent X j < columnContent Y j ∧ ∃ Z : J → Finset (Fin n),
      (∀ s, P s (Z s)) ∧ columnContent Z = columnContent X - Finsupp.single i 1 +
        Finsupp.single j 1 := by
  classical
  let dist (Z : J → Finset (Fin n)) := ∑ s, (Z s \ Y s).card
  let target := ∃ j, columnContent X j < columnContent Y j ∧ ∃ Z : J → Finset (Fin n),
    (∀ s, P s (Z s)) ∧ columnContent Z = columnContent X - Finsupp.single i 1 +
      Finsupp.single j 1
  change target
  suffices advance : ∀ d (Z : J → Finset (Fin n)) (j : Fin n), dist Z = d →
      (∀ s, P s (Z s)) →
      columnContent Z + Finsupp.single i 1 = columnContent X + Finsupp.single j 1 → target from
    advance (dist X) X i rfl hx rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro Z j hd hZ hcontent
    by_cases hj : columnContent X j < columnContent Y j
    · have hle : Finsupp.single i 1 ≤ columnContent X := Finsupp.single_le_iff.mpr (by lia)
      refine ⟨j, hj, Z, hZ, add_right_cancel (b := Finsupp.single i 1) ?_⟩
      calc
        columnContent Z + Finsupp.single i 1 = columnContent X + Finsupp.single j 1 := hcontent
        _ = columnContent X - Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single i 1 := by
          rw [add_right_comm, tsub_add_cancel_of_le hle]
    have hexcess : columnContent Y j < columnContent Z j := by
      have he := DFunLike.congr_fun hcontent j
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at he
      by_cases hji : j = i
      · subst j
        simp only [Finsupp.single_eq_same, add_right_cancel_iff] at he
        rwa [he]
      · rw [Finsupp.single_eq_of_ne hji, add_zero] at he
        lia
    have hs : ∃ s, j ∈ Z s ∧ j ∉ Y s := by
      by_contra! hn
      apply (not_le_of_gt hexcess)
      rw [columnContent_apply, columnContent_apply]
      apply Finset.sum_le_sum
      intro s _
      by_cases hjs : j ∈ Z s
      · simp [hjs, hn s hjs]
      · simp [hjs]
    obtain ⟨s, hjZ, hjY⟩ := hs
    obtain ⟨t, htY, htZ, ht⟩ := h s (Z s) (Y s) (hZ s) (hy s) j hjZ hjY
    let W := insert t ((Z s).erase j)
    let Z' := Function.update Z s W
    have hZ' (q : J) : P q (Z' q) := by
      by_cases hqs : q = s
      · subst q
        simpa [Z', W] using ht
      · simpa [Z', hqs] using hZ q
    let c (U : Finset (Fin n)) : Fin n →₀ ℕ := ∑ l ∈ U, Finsupp.single l 1
    have hlocal : c W + Finsupp.single j 1 = c (Z s) + Finsupp.single t 1 := by
      have hnot : t ∉ (Z s).erase j := fun he ↦ htZ (Finset.mem_of_mem_erase he)
      dsimp only [c, W]
      rw [Finset.sum_insert hnot, add_assoc, Finset.sum_erase_add _ _ hjZ, add_comm]
    have hchange : columnContent Z' + c (Z s) = columnContent Z + c W :=
      sum_update_add_old Z s W (fun _ U ↦ c U)
    have hcount : columnContent Z' + Finsupp.single j 1 =
        columnContent Z + Finsupp.single t 1 := by
      apply add_right_cancel (b := c (Z s))
      calc
        _ = (columnContent Z' + c (Z s)) + Finsupp.single j 1 := by ac_rfl
        _ = columnContent Z + (c W + Finsupp.single j 1) := by rw [hchange, add_assoc]
        _ = _ := by rw [hlocal]; ac_rfl
    have hcontent' : columnContent Z' + Finsupp.single i 1 =
        columnContent X + Finsupp.single t 1 := by
      apply add_right_cancel (b := Finsupp.single j 1)
      calc
        _ = (columnContent Z' + Finsupp.single j 1) + Finsupp.single i 1 := by ac_rfl
        _ = (columnContent Z + Finsupp.single i 1) + Finsupp.single t 1 := by rw [hcount]; ac_rfl
        _ = _ := by rw [hcontent]; ac_rfl
    have hdist : dist Z' + (Z s \ Y s).card = dist Z + (W \ Y s).card :=
      sum_update_add_old Z s W (fun q U ↦ (U \ Y q).card)
    have hdrop : (W \ Y s).card < (Z s \ Y s).card := by
      have hmem : j ∈ Z s \ Y s := Finset.mem_sdiff.mpr ⟨hjZ, hjY⟩
      have hpos : 0 < (Z s \ Y s).card := Finset.card_pos.mpr ⟨j, hmem⟩
      dsimp only [W]
      rw [Finset.insert_sdiff_of_mem _ htY, Finset.erase_sdiff_comm, Finset.card_erase_of_mem hmem]
      lia
    exact ih (dist Z') (by lia) Z' t rfl hZ' hcontent'

end FlaggedSkewSchur
