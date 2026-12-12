/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Multiset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Order.Interval.Finset.Fin

/-! # Strict inequalities between two rows after sorting -/

public section

namespace FlaggedSkewSchur

/-- The cells of a row occupying columns in the half-open interval `[u,p)`. -/
@[expose] def rowCols {w : ℕ} (u p : ℕ) : Finset (Fin w) :=
  Finset.univ.filter fun j ↦ u ≤ j.val ∧ j.val < p

/-- The bag of entries in a row occupying columns `[u,p)`. -/
@[expose] def rowBag {w : ℕ} (u p : ℕ) (f : Fin w → ℕ) : Multiset ℕ :=
  (rowCols u p).val.map f

private theorem mem_rowCols {w u p : ℕ} {j : Fin w} :
    j ∈ rowCols u p ↔ u ≤ j.val ∧ j.val < p := by
  simp [rowCols]

/-- A row has one cell at every column in its interval. -/
theorem card_rowCols {w u p : ℕ} (hp : p ≤ w) : (rowCols (w := w) u p).card = p - u := by
  have he : (rowCols u p).map (Fin.valEmbedding (n := w)) = Finset.Ico u p := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj, hjx⟩ := Finset.mem_map.mp hx
      change j.val = x at hjx
      rw [← hjx, Finset.mem_Ico]
      exact mem_rowCols.mp hj
    · intro hx
      obtain ⟨hu, hp'⟩ := Finset.mem_Ico.mp hx
      exact Finset.mem_map.mpr ⟨⟨x, hp'.trans_le hp⟩, mem_rowCols.mpr ⟨hu, hp'⟩, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, he, Nat.card_Ico]

private theorem getD_iff_lt_length_filter (P : ℕ → Prop) [DecidablePred P]
    (hd : ∀ {i j}, i ≤ j → P j → P i) (l : List ℕ) (hl : l.Pairwise (· ≤ ·))
    (k : ℕ) (hk : k < l.length) : P (l.getD k 0) ↔ k < (l.filter P).length := by
  induction l generalizing k with
  | nil => exact (Nat.not_lt_zero k hk).elim
  | cons x l ih =>
    by_cases hx : P x
    · rw [List.filter_cons_of_pos (p := fun b ↦ decide (P b)) (decide_eq_true hx),
        List.length_cons]
      cases k with
      | zero => simp [hx]
      | succ k =>
        rw [List.getD_cons_succ, Nat.succ_lt_succ_iff]
        exact ih (List.pairwise_cons.mp hl).2 k (Nat.lt_of_succ_lt_succ hk)
    · have hnone (a : ℕ) (ha : a ∈ x :: l) : ¬ P a := by
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hx
        · exact fun h ↦ hx (hd ((List.pairwise_cons.mp hl).1 a ha) h)
      have hfilter : (x :: l).filter P = [] :=
        List.filter_eq_nil_iff.mpr fun a ha h ↦ hnone a ha (of_decide_eq_true h)
      have hmem : (x :: l).getD k 0 ∈ x :: l := by
        rw [List.getD_eq_getElem _ _ hk]
        exact List.get_mem _ ⟨k, hk⟩
      rw [hfilter, List.length_nil]
      exact iff_of_false (hnone _ hmem) (Nat.not_lt_zero k)

private theorem length_sort_rowBag {w u p : ℕ} (f : Fin w → ℕ) (hp : p ≤ w) :
    ((rowBag u p f).sort (· ≤ ·)).length = p - u := by
  rw [Multiset.length_sort, rowBag, Multiset.card_map, ← Finset.card_def, card_rowCols hp]

private theorem length_filter_sort_rowBag {w u p : ℕ} (f : Fin w → ℕ)
    (P : ℕ → Prop) [DecidablePred P] :
    (((rowBag u p f).sort (· ≤ ·)).filter P).length =
      ((rowCols u p).filter fun j ↦ P (f j)).card := by
  change (((((rowBag u p f).sort (· ≤ ·)).filter P) : List ℕ) : Multiset ℕ).card = _
  rw [← Multiset.filter_coe, Multiset.sort_eq, rowBag, Multiset.filter_map,
    Multiset.card_map, ← Finset.filter_val]
  rfl

/-- If two rows increase strictly down each common column, sorting each row preserves
that inequality when the upper row begins and ends weakly to the right. -/
theorem sort_rows_lt {w u v p q c : ℕ} (f g : Fin w → ℕ) (hv : v ≤ u) (hp : q ≤ p)
    (hw : p ≤ w) (hc : u ≤ c) (hc' : c < q)
    (h : ∀ j : Fin w, u ≤ j.val → j.val < q → f j < g j) :
    ((rowBag u p f).sort (· ≤ ·)).getD (c-u) 0 <
      ((rowBag v q g).sort (· ≤ ·)).getD (c-v) 0 := by
  let l := (rowBag v q g).sort (· ≤ ·)
  let y := l.getD (c-v) 0
  let A := (rowCols v q).filter fun j ↦ g j ≤ y
  let B := A.filter fun j ↦ u ≤ j.val
  let F := (rowCols u p).filter fun j ↦ f j < y
  have hl : c-v < l.length := by
    change c-v < ((rowBag v q g).sort (· ≤ ·)).length
    rw [length_sort_rowBag g (hp.trans hw)]
    lia
  have hA : c-v < A.card := by
    change c-v < ((rowCols v q).filter fun j ↦ g j ≤ y).card
    rw [← length_filter_sort_rowBag g (· ≤ y)]
    exact (getD_iff_lt_length_filter (· ≤ y) (fun hij hj ↦ hij.trans hj) l
      (Multiset.pairwise_sort _ _) _ hl).mp le_rfl
  have hbad : (A.filter fun j ↦ ¬ u ≤ j.val).card ≤ u - v := by
    have huw : u ≤ w := by lia
    rw [← card_rowCols (w := w) (u := v) huw]
    apply Finset.card_le_card
    intro j hj
    obtain ⟨hja, hju⟩ := Finset.mem_filter.mp hj
    exact mem_rowCols.mpr ⟨(mem_rowCols.mp (Finset.mem_filter.mp hja).1).1, lt_of_not_ge hju⟩
  have hsum : B.card + (A.filter fun j ↦ ¬ u ≤ j.val).card = A.card :=
    Finset.card_filter_add_card_filter_not (s := A) (fun j ↦ u ≤ j.val)
  have hBF : B.card ≤ F.card := by
    apply Finset.card_le_card
    intro j hj
    obtain ⟨hja, hju⟩ := Finset.mem_filter.mp hj
    obtain ⟨hjq, hgy⟩ := Finset.mem_filter.mp hja
    have hjq' := (mem_rowCols.mp hjq).2
    exact Finset.mem_filter.mpr ⟨mem_rowCols.mpr ⟨hju, hjq'.trans_le hp⟩,
      (h j hju hjq').trans_le hgy⟩
  have hf : c-u < ((rowBag u p f).sort (· ≤ ·)).length := by
    rw [length_sort_rowBag f hw]
    lia
  change ((rowBag u p f).sort (· ≤ ·)).getD (c-u) 0 < y
  apply (getD_iff_lt_length_filter (· < y) (fun hij hj ↦ hij.trans_lt hj) _
    (Multiset.pairwise_sort _ _) _ hf).mpr
  rw [length_filter_sort_rowBag]
  change c-u < F.card
  lia

end FlaggedSkewSchur
