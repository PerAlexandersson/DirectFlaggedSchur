/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.StepSwitch
public import DirectFlaggedSchur.SwitchMatrix
public import DirectFlaggedSchur.SideCriterion

/-! # Indexing a row of the switch matrix by the second corner -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D : Finset (Cell m w)} {γ : Fin (n + 1) → ℕ}
  {S M : Type}

@[expose] noncomputable def outerCorner (i : ↥(cutRank D γ 1)) (t : ↥(cutRank D γ 2))
    (hit : i.val ⊆ t.val) : Corner t.val :=
  ⟨(false, stepCell i t hit), stepCell_outer i t hit⟩

@[expose] noncomputable def innerCorner (s : ↥(cutRank D γ 0)) (i : ↥(cutRank D γ 1))
    (hsi : s.val ⊆ i.val) : Corner (D \ s.val) :=
  ⟨(true, stepCell s i hsi), stepCell_inner s i hsi⟩

/-- Only cells carrying nonzero mass need to determine a retained chain. -/
structure CornerRow (B : S → M → ℝ) (e : M → ℝ) (l : S → ℝ) (τ : S → Equiv.Perm M)
    (i : M) (p : Corner D) (F : Cell m w → ℝ) (cell : M → Cell m w → Prop) where
  C : Finset S
  y : S → Cell m w
  weight : ∀ s ∈ C, l s * (B s i * e i) = F (y s)
  outside : ∀ s ∉ C, B s i * e i = 0
  inj : Set.InjOn y ↑C
  extreme : ∀ s ∈ C, Extreme (D.erase p.val.2) p.val.1 (y s)
  cover : ∀ z, Extreme (D.erase p.val.2) p.val.1 z → F z ≠ 0 → ∃ s ∈ C, y s = z
  fixed : ∀ s ∈ C, τ s i = i ↔ ¬ Extreme D p.val.1 (y s)
  off : ∀ j, i ≠ j → ∀ z, cell j z → ∀ s ∈ C, τ s i = j ↔ y s = z

end FlaggedSkewSchur
