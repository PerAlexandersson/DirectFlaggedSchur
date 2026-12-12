/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.FlagFilter
import DirectFlaggedSchur.RowCost
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Weighted ordinary tableaux converge to flagged tableaux

At each internal cut we charge a row for missing entries required by its
upper flag and for entries already present before its lower flag.
We keep both boundaries of the original shape fixed throughout.
-/

@[expose] public section

namespace FlaggedSkewSchur

open Filter MvPolynomial LatticePath Finset
open scoped Topology

variable {m : ℕ} (lam mu a b : Fin m → ℕ)

/-- The right boundary after reading all letters through `k`. -/
def prefixShape (T : ∀ i, Sym ℕ (lam i - mu i)) (k : ℕ) (i : Fin m) : ℕ :=
  mu i + ((T i : Multiset ℕ).filter (· ≤ k)).card

/-- The total exponent of the penalty parameter. -/
def tableauCost (n : ℕ) (T : ∀ i, Sym ℕ (lam i - mu i)) : ℕ :=
  ∑ k ∈ Ico 1 n, ∑ i, ((if b i ≤ k then lam i - prefixShape lam mu T k i else 0) +
    (if k < a i then prefixShape lam mu T k i - mu i else 0))

/-- The full weight uses the same boundary potential at every internal cut. -/
noncomputable def directWeight (n N : ℕ) (T : ∀ i, Sym ℕ (lam i - mu i)) : ℝ :=
  ∏ k ∈ Ico 1 n, directPenalty lam mu a b N k (prefixShape lam mu T k)

theorem directWeight_eq_pow (n N : ℕ) (T : ∀ i, Sym ℕ (lam i - mu i)) :
    directWeight lam mu a b n N T = (1 / ((N : ℝ) + 1)) ^ tableauCost lam mu a b n T := by
  simp only [directWeight, tableauCost, directPenalty, ← Finset.prod_pow_eq_pow_sum]

/-- A tableau survives precisely when each row respects its two flags. -/
theorem tableauCost_eq_zero_iff {n : ℕ} (ha : ∀ i, 1 ≤ a i) (hab : a ≤ b) (hb : ∀ i, b i ≤ n)
    (T : ∀ i, Sym ℕ (lam i - mu i)) (hT : T ∈ flaggedTableaux lam mu (fun _ ↦ 1) (fun _ ↦ n)) :
    tableauCost lam mu a b n T = 0 ↔
      ∀ i, ∀ x ∈ (T i : Multiset ℕ), a i ≤ x ∧ x ≤ b i := by
  rw [tableauCost, Finset.sum_comm]
  simp only [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _), mem_univ,
    forall_const]
  exact forall_congr' fun i ↦
    rowCost_eq_zero_iff _ (T i).property (ha i) (hab i) (hb i) (mem_tableau_bounds hT i)

/-- Weighted sum on ordinary tableaux, on the original alphabet `1,…,n`. -/
noncomputable def directPolynomial (n N : ℕ) : MvPolynomial (Fin n) ℝ :=
  ∑ T ∈ flaggedTableaux lam mu (fun _ ↦ 1) (fun _ ↦ n),
    C (directWeight lam mu a b n N T) * ∏ i,
      ((T i : Multiset ℕ).map (finLetterWeight ℝ n)).prod

/-- Coefficientwise convergence, including the empty shape and the one-letter alphabet. -/
theorem tendsto_directPolynomial_coeff {n : ℕ} (ha : ∀ i, 1 ≤ a i) (hab : a ≤ b)
    (hb : ∀ i, b i ≤ n) (β : Fin n →₀ ℕ) :
    Tendsto (fun N ↦ (directPolynomial lam mu a b n N).coeff β)
      atTop (𝓝 ((flaggedSkewSchurFin ℝ n lam mu a b).coeff β)) := by
  simp only [directPolynomial, coeff_sum, coeff_C_mul, flaggedSkewSchurFin, flaggedSkewSchur]
  rw [flaggedTableaux_filter lam mu a b ha hb, Finset.sum_filter]
  apply tendsto_finsetSum
  intro T hT
  have he := tableauCost_eq_zero_iff lam mu a b ha hab hb T hT
  simp only [directWeight_eq_pow, ← he]
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow (tableauCost lam mu a b n T)
  split
  · rename_i hz
    simp only [hz, pow_zero, one_mul]
    exact tendsto_const_nhds
  · rename_i hn
    rw [zero_pow hn] at h
    simpa only [zero_mul] using h.mul_const
      ((∏ i, ((T i : Multiset ℕ).map (finLetterWeight ℝ n)).prod).coeff β)

open RealRooted.Lorentzian Finsupp

/-- After convergence only support exchange and the weighted quadratic estimate remain. -/
theorem normalization_of_exchange_and_slices {n : ℕ} (ha : ∀ i, 1 ≤ a i) (hab : a ≤ b)
    (hb : ∀ i, b i ≤ n)
    (hs : IsMConvex ((flaggedSkewSchurFin ℝ n lam mu a b).support : Set (Fin n →₀ ℕ)))
    (hi : ∀ β : Fin n →₀ ℕ, (∑ i, β i) + 2 = ∑ r, (lam r - mu r) →
      ∀ᶠ N in atTop, HasAtMostOnePositiveEigenvalue
        (Matrix.of fun i j ↦
          (directPolynomial lam mu a b n N).coeff (β + single i 1 + single j 1))) :
    (flaggedSkewSchurFin ℝ n lam mu a b).HasLorentzianNormalization
      (∑ r, (lam r - mu r)) :=
  normalization_of_direct_slices lam mu a b (directPolynomial lam mu a b n) hs
    (tendsto_directPolynomial_coeff lam mu a b ha hab hb) hi

end FlaggedSkewSchur
