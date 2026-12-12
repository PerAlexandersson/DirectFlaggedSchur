/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Marked

/-! # Sorting two columns on the rows they share -/

@[expose] public section

namespace FlaggedSkewSchur

variable {m w n : ℕ} {D : Finset (Cell m w)}

def StrictColumns (T : D → Fin n) : Prop :=
  ∀ x y : D, x.val.2 = y.val.2 → x.val.1 < y.val.1 → T x < T y

def sortPair (T : D → Fin n) (i j : Fin w) (x : D) : Fin n :=
  if x.val.2 = i then
    if h : (x.val.1, j) ∈ D then min (T x) (T ⟨_, h⟩) else T x
  else if x.val.2 = j then
    if h : (x.val.1, i) ∈ D then max (T x) (T ⟨_, h⟩) else T x
  else T x

end FlaggedSkewSchur
