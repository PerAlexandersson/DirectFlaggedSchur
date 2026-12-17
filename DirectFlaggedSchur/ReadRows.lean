/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.RowSort
public import DirectFlaggedSchur.FlagFilter
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn

/-! # Reading a tableau row as a multiset -/

public section

namespace FlaggedSkewSchur

/-- Reading a row by its column offsets recovers the original multiset. -/
theorem read_rowBag {w u p : ℕ} (T : Sym ℕ (p - u)) (hw : p ≤ w) (f : Fin w → ℕ)
    (hf : ∀ j : Fin w, u ≤ j.val → j.val < p →
      f j = ((T : Multiset ℕ).sort (· ≤ ·)).getD (j.val - u) 0) :
    rowBag u p f = (T : Multiset ℕ) := by
  let L := (T : Multiset ℕ).sort (· ≤ ·)
  have hlen : L.length = p - u := by simp [L]
  let e : Fin L.length ↪ Fin w :=
    ⟨fun i ↦ ⟨u + i.val, by lia⟩, fun i j h ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  have he (i : Fin L.length) : u ≤ (e i).val ∧ (e i).val < p := by
    change u ≤ u + i.val ∧ u + i.val < p
    lia
  have hcols : Finset.univ.map e = rowCols u p := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro j hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he i⟩
    · rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, card_rowCols hw, hlen]
  have hread : f ∘ e = L.get := by
    funext i
    rw [Function.comp_apply, hf (e i) (he i).1 (he i).2,
      show (e i).val - u = i.val from Nat.add_sub_cancel_left u i.val]
    exact List.getD_eq_get L 0 i
  rw [rowBag, ← hcols, Finset.map_val, Multiset.map_map, hread, Fin.univ_val_map, List.ofFn_get]
  exact Multiset.sort_eq _ _

end FlaggedSkewSchur
