/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.FamilyExchange
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.ByContra

/-! # Capacity witnesses for forced full columns -/

public section

namespace FlaggedSkewSchur

variable {J : Type} {n : ℕ}

/-- A content fits when its letters can be placed in columns of the given capacities. -/
@[expose] def Fits [Fintype J] (H : J → ℕ) (u : Fin n →₀ ℕ) : Prop :=
  ∃ X : J → Finset (Fin n), (∀ j, (X j).card ≤ H j) ∧ columnContent X = u

variable [DecidableEq J]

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

omit [DecidableEq J] in
/-- A single move makes room in the source column. -/
private theorem move_to_vacancy {H : J → ℕ} {X : J → Finset (Fin n)}
    (hX : ∀ j, (X j).card ≤ H j) {a b : J} (hv : (X b).card < H b)
    {z : Fin n} (ha : z ∈ X a) (hb : z ∉ X b) :
    ∃ Y : J → Finset (Fin n), (∀ j, (Y j).card ≤ H j) ∧ columnContent Y = columnContent X ∧
      (Y a).card < H a ∧ Y a ⊆ X a ∧ ∀ j, j ≠ a → j ≠ b → Y j = X j := by
  classical
  have hab : a ≠ b := fun he ↦ hb (he ▸ ha)
  let Y := moveLetter X a b z
  have hYa : Y a = (X a).erase z := by simp [Y, moveLetter, hab]
  have hYb : Y b = insert z (X b) := by simp [Y, moveLetter]
  have hfix (j) (hja : j ≠ a) (hjb : j ≠ b) : Y j = X j := by
    simp [Y, moveLetter, hja, hjb]
  have hlt : (Y a).card < H a := by
    rw [hYa]
    exact (Finset.card_erase_lt_of_mem ha).trans_le (hX a)
  refine ⟨Y, ?_, columnContent_moveLetter X hab ha hb, hlt, hYa ▸ Finset.erase_subset _ _, hfix⟩
  intro j
  by_cases ja : j = a
  · exact ja.symm ▸ hlt.le
  by_cases jb : j = b
  · subst j
    rw [hYb, Finset.card_insert_of_notMem hb]
    exact hv
  rw [hfix j ja jb]
  exact hX j

omit [DecidableEq J] in
/-- A placement with a vacancy in a shortest possible column gives one tight
set containing every letter that cannot be added. Its size bounds the height
of every column that is full in all placements. -/
theorem shortest_vacancy (H : J → ℕ) (u : Fin n →₀ ℕ) (h : Fits H u) :
    ∃ Z : Finset (Fin n), (∑ z ∈ Z, u z) = ∑ j, min Z.card (H j) ∧
      (∀ i, (∀ X : J → Finset (Fin n), (∀ j, (X j).card ≤ H j) →
        columnContent X = u → (X i).card = H i) → H i ≤ Z.card) ∧
      ∀ z, ¬ Fits H (u + Finsupp.single z 1) → z ∈ Z := by
  classical
  let V (j : J) := ∃ X : J → Finset (Fin n), (∀ k, (X k).card ≤ H k) ∧
    columnContent X = u ∧ (X j).card < H j
  -- Choose a placement with a vacancy in a shortest possible column.
  have chooseX : ∃ X : J → Finset (Fin n), (∀ j, (X j).card ≤ H j) ∧
      columnContent X = u ∧ ∀ j, V j → ∃ k, (X k).card < H k ∧ H k ≤ H j := by
    by_cases hv : (Finset.univ.filter V).Nonempty
    · obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image _ H hv
      obtain ⟨X, hX, hu, hlt⟩ := (Finset.mem_filter.mp hk).2
      exact ⟨X, hX, hu, fun j hj ↦ ⟨k, hlt, hmin j (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hj⟩)⟩⟩
    obtain ⟨X, hX, hu⟩ := h
    exact ⟨X, hX, hu, fun j hj ↦ (hv ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩).elim⟩
  obtain ⟨X, hX, hu, hmin⟩ := chooseX
  -- One move suffices to make room in any column that can have a vacancy.
  have room (j : J) (hj : V j) :
      ∃ Y : J → Finset (Fin n), (∀ a, (Y a).card ≤ H a) ∧ columnContent Y = u ∧
        (Y j).card < H j ∧ Y j ⊆ X j ∧ ∀ q, ¬ V q → Y q = X q := by
    by_cases hv : (X j).card < H j
    · exact ⟨X, hX, hu, hv, fun _ h ↦ h, fun _ _ ↦ rfl⟩
    obtain ⟨k, hk, hkj⟩ := hmin j hj
    have hns : ¬ X j ⊆ X k := fun hs ↦ hv ((Finset.card_le_card hs).trans_lt (hk.trans_le hkj))
    obtain ⟨a, ha, hak⟩ := Finset.not_subset.mp hns
    obtain ⟨Y, hY, he, hl, hs, hfix⟩ := move_to_vacancy hX hk ha hak
    refine ⟨Y, hY, he.trans hu, hl, hs, fun q hq ↦ hfix q ?_ ?_⟩
    · exact fun e ↦ hq (e.symm ▸ hj)
    · exact fun e ↦ hq ⟨X, hX, hu, e.symm ▸ hk⟩
  let Z := Finset.univ.filter fun z ↦ ∀ j, V j → z ∈ X j
  have hfull (j : J) (hj : ¬ V j) : (X j).card = H j :=
    (hX j).eq_or_lt.resolve_right fun hlt ↦ hj ⟨X, hX, hu, hlt⟩
  have hZsub (j : J) (hj : V j) : Z ⊆ X j := fun _ hz ↦ (Finset.mem_filter.mp hz).2 j hj
  have hXsub (q : J) (hq : ¬ V q) : X q ⊆ Z := by
    intro z hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj ↦ ?_⟩
    obtain ⟨Y, hY, he, hl, hs, hfix⟩ := room j hj
    by_contra hn
    have hzY : z ∈ Y q := by rwa [hfix q hq]
    obtain ⟨U, hU, he', hl', _⟩ := move_to_vacancy hY hl hzY (fun h ↦ hn (hs h))
    exact hq ⟨U, hU, he'.trans he, hl'⟩
  have hcount (j : J) : (Z.filter fun z ↦ z ∈ X j).card = min Z.card (H j) := by
    by_cases hj : ¬ V j
    · have hEq : Z.filter (fun z ↦ z ∈ X j) = X j := by
        ext z
        exact Finset.mem_filter.trans (and_iff_right_of_imp fun hz ↦ hXsub j hj hz)
      have hle : H j ≤ Z.card := (hfull j hj) ▸ Finset.card_le_card (hXsub j hj)
      rw [hEq, hfull j hj, min_eq_right hle]
    · push Not at hj
      have hle : Z.card ≤ H j := (Finset.card_le_card (hZsub j hj)).trans (hX j)
      rw [Finset.filter_eq_self.mpr (hZsub j hj), min_eq_left hle]
  refine ⟨Z, ?_, ?_, ?_⟩
  · rw [← hu]
    simp only [columnContent_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, hcount j]
  · intro i hf
    have hi : ¬ V i := fun ⟨Y, hY, he, hv⟩ ↦ hv.ne (hf Y hY he)
    rw [← hfull i hi]
    exact Finset.card_le_card (hXsub i hi)
  · intro z hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj ↦ ?_⟩
    obtain ⟨Y, hY, he, hl, hs, _⟩ := room j hj
    by_contra hn
    have hzy : z ∉ Y j := fun h ↦ hn (hs h)
    apply hz
    refine ⟨Function.update Y j (insert z (Y j)), fun k ↦ ?_, ?_⟩
    · by_cases hk : k = j
      · subst k
        rw [Function.update_self, Finset.card_insert_of_notMem hzy]
        exact hl
      rw [Function.update_of_ne hk]
      exact hY k
    · rw [← he]
      unfold columnContent
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
        ← Finset.sum_erase_add Finset.univ (fun k ↦ ∑ i ∈ Y k, Finsupp.single i 1)
          (Finset.mem_univ j), Function.update_self, Finset.sum_insert hzy, add_comm
          (Finsupp.single z 1), ← add_assoc]
      congr 2
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

omit [DecidableEq J] in
/-- If every placement of a fitting content fills column `i`, a set of letters
that saturates its total capacity contains at least `H i` letters. -/
theorem vacancy (H : J → ℕ) (u : Fin n →₀ ℕ) (i : J) (h : Fits H u)
    (hf : ∀ X : J → Finset (Fin n), (∀ j, (X j).card ≤ H j) →
      columnContent X = u → (X i).card = H i) :
    ∃ Z : Finset (Fin n), H i ≤ Z.card ∧ (∑ z ∈ Z, u z) = ∑ j, min Z.card (H j) := by
  obtain ⟨Z, hZ, hfull, _⟩ := shortest_vacancy H u h
  exact ⟨Z, hfull i hf, hZ⟩

end FlaggedSkewSchur
