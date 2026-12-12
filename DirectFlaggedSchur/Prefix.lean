/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Marked
public import Mathlib.Data.Finset.Powerset

/-! # The cut before the last letter -/

@[expose] public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D S : Finset (Cell m w)}

/-- An order ideal in the diagram. -/
def Prefix (D S : Finset (Cell m w)) : Prop :=
  S ⊆ D ∧ ∀ x ∈ D, ∀ y ∈ S, x ≤ y → x ∈ S

theorem Prefix.skew (h : Prefix D S) (hD : Skew D) : Skew S := by
  intro x hx y hy z hxz hzy
  exact h.2 z (hD x (h.1 hx) y (h.1 hy) z hxz hzy) y hy hzy

theorem Prefix.complement_skew (h : Prefix D S) (hD : Skew D) : Skew (D \ S) := by
  intro x hx y hy z hxz hzy
  obtain ⟨hxD, hxS⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨hD x hxD y (mem_sdiff.mp hy).1 z hxz hzy, fun hz ↦
    hxS (h.2 x hxD z hz hxz)⟩

/-- Fill the complement of the prefix with the last letter. -/
def joinLast (D : Finset (Cell m w)) (T : S → Fin n) (x : D) : Fin (n + 1) :=
  if h : x.val ∈ S then (T ⟨x.val, h⟩).castSucc else Fin.last n

/-- The factor introduced by the new internal cut on the left shape. -/
noncomputable def cutFactor (n : ℕ) (q : Factors m w) (S : Finset (Cell m w)) : ℝ :=
  ∏ x ∈ S, q n x

end FlaggedSkewSchur
