/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.RowSort
public import DirectFlaggedSchur.FlagFilter
import Mathlib.Data.List.GetD

/-! # Reading a tableau row as a multiset -/

public section

namespace FlaggedSkewSchur

/-- Reading a row by its column offsets recovers the original multiset. -/
theorem read_rowBag {w u p : ℕ} (T : Sym ℕ (p - u)) (hw : p ≤ w) (f : Fin w → ℕ)
    (hf : ∀ j : Fin w, u ≤ j.val → j.val < p →
      f j = ((T : Multiset ℕ).sort (· ≤ ·)).getD (j.val - u) 0) :
    rowBag u p f = (T : Multiset ℕ) := by
  let e : Fin (p - u) ↪ Fin w :=
    ⟨fun i ↦ ⟨u + i.val, by have hi := i.isLt; lia⟩, by
      intro i j h
      apply Fin.ext
      have he := congrArg Fin.val h
      change u + i.val = u + j.val at he
      exact Nat.add_left_cancel he⟩
  have he (i : Fin (p - u)) : u ≤ (e i).val ∧ (e i).val < p := by
    change u ≤ u + i.val ∧ u + i.val < p
    have hi := i.isLt
    lia
  have hcols : Finset.univ.map e = rowCols u p := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro j hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
      rw [rowCols]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he i⟩
    · rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, card_rowCols hw]
  let L := (T : Multiset ℕ).sort (· ≤ ·)
  have hlen : L.length = p - u := by
    simp only [L, Multiset.length_sort, Sym.card_coe]
  have hread : List.ofFn (f ∘ e) = L := by
    refine List.ext_getElem ?_ ?_
    · rw [List.length_ofFn, hlen]
    · intro i hi hiL
      rw [List.getElem_ofFn]
      let k : Fin (p - u) := ⟨i, by simpa only [List.length_ofFn] using hi⟩
      change f (e k) = L[i]
      have hoff : (e k).val - u = i := Nat.add_sub_cancel_left u i
      rw [hf (e k) (he k).1 (he k).2, hoff]
      exact List.getD_eq_getElem L 0 hiL
  rw [rowBag, ← hcols, Finset.map_val, Multiset.map_map, Fin.univ_val_map, hread]
  exact Multiset.sort_eq _ _

end FlaggedSkewSchur
