/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.CutSquare
public import DirectFlaggedSchur.SplitMatrix
import DirectFlaggedSchur.CutSupport

/-! # Reduction to a connected cut at the same alphabet size

If an extra copy of the largest letter does not fit, we factor out the
short columns. Every remaining column must then carry the largest letter.
This forces the top strip and lets us use the same cut in both cases.
-/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D : Finset (Cell m w)} {γ : Fin (n + 1) → ℕ} {q : Factors m w}

/-- When the last multiplicity is the width, the top strip, if present,
uses every column. Its set of columns determines the top vertex. -/
theorem top_subsingleton_of_full (hγ : (∑ i, γ i) + 2 = D.card) (hw : γ (Fin.last n) = w) :
    Subsingleton ↥(cutRank D γ 2) := by
  have hall (t : ↥(cutRank D γ 2)) : selected t = univ := by
    apply eq_univ_of_card
    rw [selected_card hγ, hw, Fintype.card_fin]
  exact ⟨fun t u ↦ selected_injective hγ ((hall t).trans (hall u).symm)⟩

/-- It suffices to prove the marked bound for connected cuts. In the
saturated case we apply the cut once to the compressed tall columns. -/
theorem markedBound_of_greedy (hD : Skew D) (hq : Admissible D (n + 1) q)
    (hγ : (∑ i, γ i) + 2 = D.card)
    (cut : ∀ {u : ℕ} (B : Finset (Cell m u)) (p : Factors m u) (δ : Fin (n + 1) → ℕ),
      Skew B → Admissible B (n + 1) p → (∑ i, δ i) + 2 = B.card →
      TopConnected B δ → MarkedBound B p δ) :
    MarkedBound D q γ := by
  classical
  by_cases hf : Fits (height D) (Finsupp.equivFunOnFinite.symm γ + Finsupp.single (Fin.last n) 1)
  · exact cut D q γ hD hq hγ (top_connected_of_extra hD hγ hf)
  by_cases hz : markedMatrix D q γ = 0
  · intro x y hx
    simp [hz] at hx
  obtain ⟨i, j, hij⟩ : ∃ i j, markedMatrix D q γ i j ≠ 0 := by
    by_contra! h
    exact hz (Matrix.ext h)
  obtain ⟨Z, ht, hl, _⟩ := greedy_counts (fits_of_marked_ne_zero hq hij) hf
  apply markedBound_of_tall hD hγ hq ht
  intro B hB _ p hp hδ
  apply cut B p _ hB hp hδ
  have hu := top_subsingleton_of_full hδ (by simp [tallContent, hl])
  exact fun h _ t u ↦ congrArg h (hu.elim t u)

end FlaggedSkewSchur
