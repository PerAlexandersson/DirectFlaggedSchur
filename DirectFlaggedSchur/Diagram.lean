/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Marked
public import DirectFlaggedSchur.RowSort
public import DirectFlaggedSchur.Convergence

/-! # Cells of a partition difference -/

@[expose] public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} (lam mu : Fin m → ℕ)

/-- Cells have zero-based row and column coordinates. -/
def diagram (w : ℕ) : Finset (Cell m w) :=
  univ.filter fun x ↦ mu x.1 ≤ x.2.val ∧ x.2.val < lam x.1

theorem mem_diagram (x : Cell m w) :
    x ∈ diagram lam mu w ↔ mu x.1 ≤ x.2.val ∧ x.2.val < lam x.1 := by
  simp [diagram]

theorem skew_diagram (hl : Antitone lam) (hm : Antitone mu) : Skew (diagram lam mu w) := by
  intro x hx y hy z hxz hzy
  exact (mem_diagram _ _ _).mpr ⟨(hm hxz.1).trans
    (((mem_diagram _ _ _).mp hx).1.trans (show x.2.val ≤ z.2.val from hxz.2)),
    (show z.2.val ≤ y.2.val from hzy.2).trans_lt
      (((mem_diagram _ _ _).mp hy).2.trans_le (hl hzy.1))⟩

/-- The row multiset model uses one-based letters. Values outside the shape
are irrelevant to the row bags. -/
def cellValue (T : diagram lam mu w → Fin n) (r : Fin m) (j : Fin w) : ℕ :=
  if h : (r, j) ∈ diagram lam mu w then (T ⟨(r, j), h⟩).val + 1 else 0

def cellRows (hw : ∀ r, lam r ≤ w) (T : diagram lam mu w → Fin n) (r : Fin m) :
    Sym ℕ (lam r - mu r) :=
  ⟨rowBag (mu r) (lam r) (cellValue lam mu T r), by
    rw [rowBag, Multiset.card_map]
    exact card_rowCols (hw r)⟩

end FlaggedSkewSchur
