/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Convergence
public import DirectFlaggedSchur.Columns
public import DirectFlaggedSchur.Vacancy
public import DirectFlaggedSchur.SwitchPotential
public import DirectFlaggedSchur.RestrictedSquare
public import DirectFlaggedSchur.LocalRestriction
public import DirectFlaggedSchur.OneLetterBounds
public import DirectFlaggedSchur.SingleLetter
public import DirectFlaggedSchur.MarkedSingle
public import DirectFlaggedSchur.MarkedSymm
public import DirectFlaggedSchur.LetterSlice
public import DirectFlaggedSchur.CellCoefficients
public import DirectFlaggedSchur.MarkedCut
public import DirectFlaggedSchur.CutSupport
public import DirectFlaggedSchur.RankEmpty
public import DirectFlaggedSchur.RankMass
public import DirectFlaggedSchur.TopConnected
public import DirectFlaggedSchur.CutSquare
public import DirectFlaggedSchur.TightContent
public import DirectFlaggedSchur.ColumnMatrix
public import DirectFlaggedSchur.CutInduction
public import DirectFlaggedSchur.CutComparison
public import DirectFlaggedSchur.LocalFaces
public import DirectFlaggedSchur.NeighborCells
public import DirectFlaggedSchur.SingleNeighbor
public import DirectFlaggedSchur.DominoFactor
public import DirectFlaggedSchur.StripObstruction
import DirectFlaggedSchur.SortScore
import DirectFlaggedSchur.SortStrict

public section

namespace FlaggedSkewSchur

open Filter LatticePath Finsupp RealRooted.Lorentzian

/-- The remaining weighted quadratic estimate implies the full weak flag theorem. -/
theorem weakFlagTheorem_of_weighted_slices
    (h : ∀ (m n : ℕ), 0 < n → ∀ (lam mu a b : Fin m → ℕ),
      Antitone lam → Antitone mu → mu ≤ lam → Monotone a → Monotone b →
      (∀ r, 1 ≤ a r) → a ≤ b → (∀ r, b r ≤ n) →
      ∀ β : Fin n →₀ ℕ, (∑ i, β i) + 2 = ∑ r, (lam r - mu r) →
        ∀ᶠ N in atTop, HasAtMostOnePositiveEigenvalue
          (Matrix.of fun i j ↦
            (directPolynomial lam mu a b n N).coeff (β + single i 1 + single j 1))) :
    WeakFlagTheorem := by
  intro m n hn lam mu a b hl hm hml hma hmb ha hab hb
  exact normalization_of_exchange_and_slices lam mu a b ha hab hb
    (flagged_support_exchange lam mu a b hn hl hm ha hb)
    (h m n hn lam mu a b hl hm hml hma hmb ha hab hb)

/-- For the direct proof it suffices to establish the weighted marked bound
for arbitrary skew diagrams and admissible cell factors. -/
theorem weakFlagTheorem_of_marked (h : WeightedMarkedTheorem) : WeakFlagTheorem := by
  apply weakFlagTheorem_of_weighted_slices
  intro m n hn lam mu a b hl hm _ ha hb _ hab _ β hβ
  exact Eventually.of_forall fun N ↦ direct_slices_of_marked h lam mu a b hn hl hm ha hb hab N β hβ

/-- The direct argument reduces to the two local blocks and their expansion. -/
theorem weakFlagTheorem_of_localCut (h : LocalCutComparison) : WeakFlagTheorem :=
  weakFlagTheorem_of_marked (weightedMarked_of_localCut h)

/-- Lorentzian normalization for doubly flagged skew Schur polynomials,
by the direct last-letter argument. -/
theorem weakFlagTheorem_direct : WeakFlagTheorem :=
  weakFlagTheorem_of_marked weightedMarked

end FlaggedSkewSchur
