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
public import DirectFlaggedSchur.StripObstruction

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

end FlaggedSkewSchur
