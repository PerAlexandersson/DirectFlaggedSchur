/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Doubly flagged skew Schur polynomials

Prove `FlaggedChallenge.statement` below. The file needs only Mathlib.
Rows and columns are indexed from zero. Letters range from 1 to n.
-/

@[expose] public section

namespace FlaggedChallenge

open Finset MvPolynomial Matrix

variable {m n : ℕ}

/-- Row i occupies columns mu i through lam i - 1. Its multiset of entries
in the closed interval [a i, b i] is read in weakly increasing order.
Entries in consecutive rows increase strictly wherever both cells exist. -/
def tableaux (lam mu a b : Fin m → ℕ) : Finset (∀ i, Sym ℕ (lam i - mu i)) :=
  (Fintype.piFinset fun i => (Icc (a i) (b i)).sym (lam i - mu i)).filter fun T =>
    ∀ i j : Fin m, (j : ℕ) = i + 1 → ∀ c < lam j, mu i ≤ c → c < lam i → mu j ≤ c →
      ((T i : Multiset ℕ).sort (· ≤ ·)).getD (c - mu i) 0 <
        ((T j : Multiset ℕ).sort (· ≤ ·)).getD (c - mu j) 0

/-- Letter j + 1 contributes the variable with index j. -/
noncomputable def letter (n : ℕ) : ℕ → MvPolynomial (Fin n) ℝ
  | 0 => 0
  | j + 1 => if h : j < n then X ⟨j, h⟩ else 0

noncomputable def schur (n : ℕ) (lam mu a b : Fin m → ℕ) : MvPolynomial (Fin n) ℝ :=
  ∑ T ∈ tableaux lam mu a b, ∏ i, ((T i : Multiset ℕ).map (letter n)).prod

/-- Divide each coefficient by the product of the factorials of its exponents. -/
noncomputable def normalize (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  .ofCoeff (Finsupp.onFinset p.support (fun α => p.coeff α / ∏ i, ((α i).factorial : ℝ))
    (fun α h => Finsupp.mem_support_iff.mpr (fun ha => h (by simp [ha]))))

def mConvex (S : Set (Fin n →₀ ℕ)) : Prop :=
  ∀ α ∈ S, ∀ β ∈ S, ∀ i, β i < α i →
    ∃ j, α j < β j ∧ α - Finsupp.single i 1 + Finsupp.single j 1 ∈ S

/-- For a symmetric matrix this says that at most one eigenvalue is positive. -/
def atMostOnePositive (H : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x y : Fin n → ℝ, 0 < x ⬝ᵥ H *ᵥ x → (x ⬝ᵥ H *ᵥ x) * (y ⬝ᵥ H *ᵥ y) ≤ (x ⬝ᵥ H *ᵥ y) ^ 2

/-- Take the indicated partial derivatives and evaluate the Hessian at zero. -/
noncomputable def hessianAt (p : MvPolynomial (Fin n) ℝ) (α : Fin n →₀ ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  let g := (List.finRange n).foldr (fun i f => (pderiv i)^[α i] f) p
  fun i j => constantCoeff (pderiv i (pderiv j g))

/-- The Hessian condition is vacuous in degrees zero and one. -/
def lorentzian (d : ℕ) (p : MvPolynomial (Fin n) ℝ) : Prop :=
  p.IsHomogeneous d ∧ (∀ α, 0 ≤ p.coeff α) ∧ mConvex (p.support : Set (Fin n →₀ ℕ)) ∧
    ∀ α : Fin n →₀ ℕ, (∑ i, α i) + 2 = d → atMostOnePositive (hessianAt p α)

/-- The factorial normalization is Lorentzian for weakly increasing row flags. -/
def statement : Prop :=
  ∀ (m n : ℕ), 0 < n → ∀ (lam mu a b : Fin m → ℕ),
    Antitone lam → Antitone mu → mu ≤ lam → Monotone a → Monotone b →
    (∀ i, 1 ≤ a i) → a ≤ b → (∀ i, b i ≤ n) →
    lorentzian (∑ i, (lam i - mu i)) (normalize (schur n lam mu a b))

-- Start your proof here.
-- theorem doubly_flagged_schur : statement := by

end FlaggedChallenge
