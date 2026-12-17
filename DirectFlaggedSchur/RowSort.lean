/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort

/-! # Strict inequalities between two rows after sorting -/

public section

namespace FlaggedSkewSchur

open Finset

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
  have h := card_filter_add_card_filter_not
    (s := univ.filter fun j : Fin w ↦ j.val < p) (fun j ↦ u ≤ j.val)
  simp only [filter_filter, not_le, ← lt_min_iff, Fin.card_filter_val_lt] at h
  simp only [rowCols, and_comm] at h ⊢
  lia

/-- Shade the inner shape and the entries satisfying a downward closed condition.
After sorting, the shaded columns form an initial segment of the same size. -/
theorem rowBag_rank {w u p c : ℕ} (f : Fin w → ℕ) (hw : p ≤ w) (hu : u ≤ c) (hp : c < p)
    (P : ℕ → Prop) [DecidablePred P] (hd : ∀ {i j}, i ≤ j → P j → P i) :
    P (((rowBag u p f).sort (· ≤ ·)).getD (c-u) 0) ↔
      c < (univ.filter fun j : Fin w ↦ j.val < u ∨ j.val < p ∧ P (f j)).card := by
  let L := (rowBag u p f).sort (· ≤ ·)
  have hc : c-u < L.length := by
    simp only [L, Multiset.length_sort, rowBag, Multiset.card_map, ← card_def, card_rowCols hw]
    lia
  have he : univ.val.map L.get = rowBag u p f := by
    rw [Fin.univ_val_map, List.ofFn_get]
    exact Multiset.sort_eq _ _
  have hn : (univ.filter fun i ↦ P (L.get i)).card =
      ((rowCols u p).filter fun j ↦ P (f j)).card := by
    simpa only [Multiset.filter_map, Multiset.card_map, ← filter_val, ← card_def, rowBag,
      Function.comp_def]
      using congrArg (fun s : Multiset ℕ ↦ (s.filter P).card) he
  have hs : (univ.filter fun j : Fin w ↦ j.val < u ∨ j.val < p ∧ P (f j)) =
      rowCols 0 u ∪ (rowCols u p).filter fun j ↦ P (f j) := by
    ext j
    simp only [mem_union, mem_filter, mem_univ, mem_rowCols]
    grind
  have hdj : Disjoint (rowCols 0 u) ((rowCols u p).filter fun j ↦ P (f j)) := by
    simp only [disjoint_left, mem_rowCols, mem_filter]
    grind
  rw [hs, card_union_of_disjoint hdj, card_rowCols (hu.trans (hp.le.trans hw)), Nat.sub_zero,
    ← hn, ← Nat.sub_lt_iff_lt_add' hu, List.getD_eq_getElem _ _ hc]
  exact (Fin.lt_card_filter_univ_iff_apply_of_imp (j := ⟨c-u, hc⟩) (fun i ↦ P (L.get i))
    (fun i j h ↦ hd (List.SortedLE.getElem_le_getElem_of_le
      (Multiset.pairwise_sort _ _).sortedLE h))).symm

/-- If two rows increase strictly down each common column, sorting each row preserves
that inequality when the upper row begins and ends weakly to the right. -/
theorem sort_rows_lt {w u v p q c : ℕ} (f g : Fin w → ℕ) (hv : v ≤ u) (hp : q ≤ p)
    (hw : p ≤ w) (hc : u ≤ c) (hc' : c < q)
    (h : ∀ j : Fin w, u ≤ j.val → j.val < q → f j < g j) :
    ((rowBag u p f).sort (· ≤ ·)).getD (c-u) 0 <
      ((rowBag v q g).sort (· ≤ ·)).getD (c-v) 0 := by
  let y := ((rowBag v q g).sort (· ≤ ·)).getD (c-v) 0
  apply (rowBag_rank f hw hc (hc'.trans_le hp) (· < y) (fun hij hj ↦ hij.trans_lt hj)).mpr
  have hA := (rowBag_rank g (hp.trans hw) (hv.trans hc) hc' (· ≤ y)
    (fun hij hj ↦ hij.trans hj)).mp le_rfl
  -- Every shaded cell below has a shaded cell above it.
  refine hA.trans_le (card_le_card fun j hj ↦ ?_)
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  rcases lt_or_ge j.val u with hju | huj
  · exact Or.inl hju
  obtain ⟨hjq, hy⟩ := hj.resolve_left (hv.trans huj).not_gt
  exact Or.inr ⟨hjq.trans_le hp, (h j huj hjq).trans_le hy⟩

end FlaggedSkewSchur
