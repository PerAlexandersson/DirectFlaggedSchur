/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.MultivariateStability.Lorentzian
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Multiset.Sort
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Direct proof of Lorentzian normalization for doubly flagged skew Schur polynomials

Standalone starting point, adapted from PerAlexandersson/FlaggedSkewSchurLorentzian
at cc3150d864e180d0928df3cb62655810404ec12c. See README for the extraction.
The final reduction requires support exchange, convergence and a bound on the slices.
-/

@[expose] public section

namespace MvPolynomial

/-- Divide each coefficient by the product of the factorials of the monomial exponents. -/
noncomputable def factorialNormalize {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℝ) :
    MvPolynomial ι ℝ :=
  .ofCoeff (Finsupp.onFinset p.support (fun α => p.coeff α / ∏ i, ((α i).factorial : ℝ))
    (fun α h => Finsupp.mem_support_iff.mpr (fun ha => h (by simp [ha]))))

@[simp] theorem coeff_factorialNormalize {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℝ)
    (α : ι →₀ ℕ) :
    (factorialNormalize p).coeff α = p.coeff α / ∏ i, ((α i).factorial : ℝ) := by
  rfl

end MvPolynomial

namespace MvPolynomial

/-- The factorial normalization of a real polynomial is Lorentzian of degree `d`. -/
def HasLorentzianNormalization {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ) : Prop :=
  RealRooted.Lorentzian.IsLorentzian d (factorialNormalize p)

end MvPolynomial

namespace MvPolynomial

open Finset Finsupp RealRooted.Lorentzian

variable {n : ℕ}

private noncomputable def factorialProduct (v : Fin n →₀ ℕ) : ℝ :=
  ∏ i, ((v i).factorial : ℝ)

private theorem factorialProduct_pos (v : Fin n →₀ ℕ) : 0 < factorialProduct v :=
  Finset.prod_pos fun i _ => by exact_mod_cast (v i).factorial_pos

private theorem factorialProduct_succ (v : Fin n →₀ ℕ) (i : Fin n) :
    factorialProduct (v + single i 1) = factorialProduct v * (v i + 1) := by
  classical
  have h (j : Fin n) : ((((v + single i 1 : Fin n →₀ ℕ) j).factorial : ℕ) : ℝ) =
      ((v j).factorial : ℝ) * (if j = i then (v i : ℝ) + 1 else 1) := by
    by_cases hij : j = i
    · subst j
      simp [Nat.factorial_succ, mul_comm]
    · simp [hij]
  unfold factorialProduct
  simp only [h, Finset.prod_mul_distrib]
  simp

private def ShiftedCoeffs (p : MvPolynomial (Fin n) ℝ) (s : Fin n →₀ ℕ)
    (g : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ v, g.coeff v = p.coeff (v + s) / factorialProduct v

private theorem shiftedCoeffs_pderiv {p g : MvPolynomial (Fin n) ℝ} {s : Fin n →₀ ℕ}
    (h : ShiftedCoeffs p s g) (i : Fin n) : ShiftedCoeffs p (single i 1 + s) (pderiv i g) := by
  intro v
  rw [coeff_pderiv, h, factorialProduct_succ, add_assoc]
  have hi : (v i : ℝ) + 1 ≠ 0 := (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one).ne'
  field_simp

private theorem shiftedCoeffs_iterate {p g : MvPolynomial (Fin n) ℝ} {s : Fin n →₀ ℕ}
    (h : ShiftedCoeffs p s g) (i : Fin n) (k : ℕ) :
    ShiftedCoeffs p (single i k + s) ((pderiv i)^[k] g) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply', single_add, add_comm (single i k),
      add_assoc]
    exact shiftedCoeffs_pderiv ih i

private theorem shiftedCoeffs_fold (p : MvPolynomial (Fin n) ℝ) (α : Fin n →₀ ℕ)
    (l : List (Fin n)) :
    ShiftedCoeffs p (l.map fun i => single i (α i)).sum
      (l.foldr (fun i g => (pderiv i)^[α i] g) (factorialNormalize p)) := by
  induction l with
  | nil =>
    intro v
    simp [factorialProduct]
  | cons i l ih => exact shiftedCoeffs_iterate ih i (α i)

/-- Every coefficient of an iterated partial derivative of the factorial normalization. -/
theorem coeff_partialDeriv_factorialNormalize (p : MvPolynomial (Fin n) ℝ) (α v : Fin n →₀ ℕ) :
    (partialDeriv α (factorialNormalize p)).coeff v = p.coeff (v + α) /
      ∏ i, ((v i).factorial : ℝ) := by
  have h := shiftedCoeffs_fold p α (List.finRange n) v
  have hs : ((List.finRange n).map fun i => single i (α i)).sum = α := by
    rw [← List.ofFn_eq_map, Fin.sum_ofFn, Finsupp.univ_sum_single]
  rwa [hs] at h

/-- Entrywise Hessian formula, without any homogeneity or sign assumption on the input. -/
theorem hessian_partialDeriv_factorialNormalize (p : MvPolynomial (Fin n) ℝ) (α : Fin n →₀ ℕ) :
    hessian (partialDeriv α (factorialNormalize p)) =
      Matrix.of (fun i j => p.coeff (α + single i 1 + single j 1)) := by
  have h : ShiftedCoeffs p α (partialDeriv α (factorialNormalize p)) :=
    coeff_partialDeriv_factorialNormalize p α
  ext i j
  rw [hessian, constantCoeff_eq, (shiftedCoeffs_pderiv (shiftedCoeffs_pderiv h j) i) 0]
  simp [factorialProduct, add_comm, add_left_comm]

@[simp] theorem support_factorialNormalize (p : MvPolynomial (Fin n) ℝ) :
    (factorialNormalize p).support = p.support := by
  ext v
  rw [mem_support_iff, mem_support_iff, coeff_factorialNormalize]
  exact (div_ne_zero_iff).trans (and_iff_left (factorialProduct_pos v).ne')

/-- The coefficient form of the criterion used for a factorially normalized polynomial.
For degree zero or one the slice condition is empty. -/
theorem hasLorentzianNormalization_iff_coefficients (p : MvPolynomial (Fin n) ℝ) (d : ℕ) :
    p.HasLorentzianNormalization d ↔
      p.IsHomogeneous d ∧ (∀ v, 0 ≤ p.coeff v) ∧ IsMConvex (p.support : Set (Fin n →₀ ℕ)) ∧
      ∀ α : Fin n →₀ ℕ, (∑ i, α i) + 2 = d →
        HasAtMostOnePositiveEigenvalue
          (Matrix.of fun i j => p.coeff (α + single i 1 + single j 1)) := by
  have hhom : (factorialNormalize p).IsHomogeneous d ↔ p.IsHomogeneous d := by
    constructor
    · intro h v hv
      apply h
      rw [← mem_support_iff, support_factorialNormalize, mem_support_iff]
      exact hv
    · intro h v hv
      apply h
      rwa [← mem_support_iff, support_factorialNormalize, mem_support_iff] at hv
  unfold HasLorentzianNormalization IsLorentzian
  rw [hhom, support_factorialNormalize]
  have hsign (v) : 0 ≤ (factorialNormalize p).coeff v ↔ 0 ≤ p.coeff v := by
    change 0 ≤ p.coeff v / factorialProduct v ↔ _
    rw [le_div_iff₀ (factorialProduct_pos v), zero_mul]
  simp only [hsign, hessian_partialDeriv_factorialNormalize]

/-- Coefficient log-concavity along a coordinate difference, including vanishing endpoints. -/
theorem HasLorentzianNormalization.coeff_mul_le_sq {p : MvPolynomial (Fin n) ℝ} {d : ℕ}
    (hp : p.HasLorentzianNormalization d) (γ : Fin n →₀ ℕ) (hγ : (∑ k, γ k) + 2 = d)
    (i j : Fin n) :
    p.coeff (γ + single i 1 + single i 1) * p.coeff (γ + single j 1 + single j 1) ≤
      p.coeff (γ + single i 1 + single j 1) ^ 2 := by
  obtain ⟨_, hnn, _, hslice⟩ := (hasLorentzianNormalization_iff_coefficients p d).mp hp
  rcases (hnn (γ + single i 1 + single i 1)).eq_or_lt with hz | hpos
  · rw [← hz, zero_mul]
    exact sq_nonneg _
  · have h := hslice γ hγ (Pi.single i 1) (Pi.single j 1)
    simp only [single_one_dotProduct, Matrix.mulVec_single_one, Matrix.col_apply,
      Matrix.of_apply] at h
    exact h hpos

end MvPolynomial

namespace RealRooted.Lorentzian

open Filter Matrix
open scoped Topology

/-- The reverse Cauchy–Schwarz condition is closed under entrywise limits.
Only eventual control of the approximating matrices is needed. -/
theorem hasAtMostOnePositiveEigenvalue_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {n : ℕ} {A : ι → Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hlim : ∀ i j, Tendsto (fun s => A s i j) l (𝓝 (B i j)))
    (hA : ∀ᶠ s in l, HasAtMostOnePositiveEigenvalue (A s)) :
    HasAtMostOnePositiveEigenvalue B := by
  have hbil (x y : Fin n → ℝ) : Tendsto (fun s => x ⬝ᵥ A s *ᵥ y) l (𝓝 (x ⬝ᵥ B *ᵥ y)) := by
    unfold dotProduct mulVec
    apply tendsto_finsetSum
    intro i _
    apply tendsto_const_nhds.mul
    exact tendsto_finsetSum _ fun j _ => (hlim i j).mul tendsto_const_nhds
  intro x y hx
  apply le_of_tendsto_of_tendsto ((hbil x x).mul (hbil y y)) ((hbil x y).pow 2)
  filter_upwards [hA, (hbil x x).eventually (eventually_gt_nhds hx)] with s hs hpos
  exact hs x y hpos

end RealRooted.Lorentzian

open Finset

namespace LatticePath

variable {m : ℕ}

/-- Flagged tableaux of shape `λ/μ` with row flags `a, b`: row `i` is a multiset of
`λ_i - μ_i` entries in `[a_i, b_i]`, placed in increasing order in the columns
`μ_i ≤ c < λ_i`, and the columns increase strictly. -/
def flaggedTableaux (lam μ a b : Fin m → ℕ) : Finset (∀ i : Fin m, Sym ℕ (lam i - μ i)) :=
  (Fintype.piFinset fun i => (Icc (a i) (b i)).sym (lam i - μ i)).filter fun T =>
    ∀ i j : Fin m, (j : ℕ) = i + 1 → ∀ c < lam j, μ i ≤ c → c < lam i → μ j ≤ c →
      ((T i : Multiset ℕ).sort (· ≤ ·)).getD (c - μ i) 0 <
        ((T j : Multiset ℕ).sort (· ≤ ·)).getD (c - μ j) 0

/-- The flagged skew Schur polynomial `s_{λ/μ}(a, b)` in the weights `w`. -/
def flaggedSkewSchur {R : Type*} [CommSemiring R] (w : ℕ → R) (lam μ a b : Fin m → ℕ) : R :=
  ∑ T ∈ flaggedTableaux lam μ a b, ∏ i, ((T i : Multiset ℕ).map w).prod

end LatticePath

namespace LatticePath

open Finset MvPolynomial

/-- On the one-based tableau alphabet, entry `j+1` has variable `X j`.
Zero and letters above `n` have weight zero. -/
noncomputable def finLetterWeight (R : Type*) [CommSemiring R] (n : ℕ) :
    ℕ → MvPolynomial (Fin n) R
  | 0 => 0
  | j + 1 => if h : j < n then X ⟨j, h⟩ else 0

/-- The polynomial enumerating flagged skew tableaux on the finite alphabet `1,...,n`. -/
noncomputable def flaggedSkewSchurFin (R : Type*) [CommSemiring R] {rows : ℕ} (n : ℕ)
    (lam mu a b : Fin rows → ℕ) : MvPolynomial (Fin n) R :=
  flaggedSkewSchur (finLetterWeight R n) lam mu a b

theorem flaggedSkewSchurFin_isHomogeneous (R : Type*) [CommSemiring R] {rows : ℕ}
    (n : ℕ) (lam mu a b : Fin rows → ℕ) :
    (flaggedSkewSchurFin R n lam mu a b).IsHomogeneous (∑ i, (lam i - mu i)) := by
  have hletter (j : ℕ) : (finLetterWeight R n j).IsHomogeneous 1 := by
    cases j with
    | zero => exact isHomogeneous_zero _ _ _
    | succ j =>
      simp only [finLetterWeight]
      split
      · exact isHomogeneous_X _ _
      · exact isHomogeneous_zero _ _ _
  have hrow (row : Multiset ℕ) :
      ((row.map (finLetterWeight R n)).prod).IsHomogeneous row.card := by
    induction row using Multiset.induction_on with
    | empty => simpa using isHomogeneous_one (Fin n) R
    | cons x s ih =>
      simpa only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_comm 1] using
        (hletter x).mul ih
  apply IsHomogeneous.sum
  intro T _
  apply IsHomogeneous.prod
  intro i _
  have hh := hrow (T i)
  have hcard : ((T i : Sym ℕ _) : Multiset ℕ).card = lam i - mu i := (T i).property
  rwa [hcard] at hh

end LatticePath

namespace FlaggedSkewSchur

/-- Manuscript target `main` (Theorem 1.2), with weakly increasing lower and upper row flags. -/
def WeakFlagTheorem : Prop :=
  ∀ (rows n : ℕ), 0 < n → ∀ (lam mu a b : Fin rows → ℕ),
    Antitone lam → Antitone mu → mu ≤ lam → Monotone a → Monotone b →
    (∀ r, 1 ≤ a r) → a ≤ b → (∀ r, b r ≤ n) →
    (LatticePath.flaggedSkewSchurFin ℝ n lam mu a b).HasLorentzianNormalization
      (∑ r, (lam r - mu r))

end FlaggedSkewSchur

namespace FlaggedSkewSchur

open Filter Finsupp MvPolynomial LatticePath RealRooted.Lorentzian
open scoped Topology

/-- The rise in capacity on adding the last letter equals the strip size. -/
theorem strip_capacity {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : ι → ℕ) (T : Finset ι) (h : ℕ)
    (hT : ∀ j ∈ T, 0 < H j) (hout : ∀ j ∉ T, H j ≤ h) :
    (∑ j, min h (H j - if j ∈ T then 1 else 0)) + T.card =
      ∑ j, min (h + 1) (H j) := by
  have hc : T.card = ∑ j : ι, if j ∈ T then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [hc, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ T
  · rw [ite_eq_left hj]
    have := hT j hj
    lia
  · rw [ite_eq_right hj]
    have := hout j hj
    lia

/-- Original boundaries stay fixed even when a request deletes a marked cell. -/
noncomputable def directPenalty {m : ℕ} (lam mu a b : Fin m → ℕ)
    (N k : ℕ) (nu : Fin m → ℕ) : ℝ :=
  (1 / ((N : ℝ) + 1)) ^
    (∑ i, ((if b i ≤ k then lam i - nu i else 0) + (if k < a i then nu i - mu i else 0)))

/-- Nonnegativity follows directly from the tableau sum. -/
theorem flagged_coeffs_nonneg {m n : ℕ} (lam mu a b : Fin m → ℕ) :
    HasNonnegCoeffs (flaggedSkewSchurFin ℝ n lam mu a b) := by
  have hw (j : ℕ) : HasNonnegCoeffs (finLetterWeight ℝ n j) := by
    cases j with
    | zero => exact HasNonnegCoeffs.zero
    | succ j =>
      simp only [finLetterWeight]
      split
      · exact HasNonnegCoeffs.X _
      · exact HasNonnegCoeffs.zero
  have hr (row : Multiset ℕ) : HasNonnegCoeffs (row.map (finLetterWeight ℝ n)).prod := by
    induction row using Multiset.induction_on with
    | empty => simpa using (HasNonnegCoeffs.one (σ := Fin n))
    | cons x s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact (hw x).mul ih
  unfold flaggedSkewSchurFin flaggedSkewSchur
  exact HasNonnegCoeffs.sum fun T _ => HasNonnegCoeffs.prod fun i _ => hr (T i)

/-- The coefficient reduction only uses the ordinary letter slices of the cut matrices. -/
theorem normalization_of_direct_slices {m n : ℕ} (lam mu a b : Fin m → ℕ)
    (F : ℕ → MvPolynomial (Fin n) ℝ)
    (hs : IsMConvex ((flaggedSkewSchurFin ℝ n lam mu a b).support : Set (Fin n →₀ ℕ)))
    (hc : ∀ β, Tendsto (fun N => (F N).coeff β)
      atTop (𝓝 ((flaggedSkewSchurFin ℝ n lam mu a b).coeff β)))
    (hi : ∀ β : Fin n →₀ ℕ, (∑ i, β i) + 2 = ∑ r, (lam r - mu r) →
      ∀ᶠ N in atTop, HasAtMostOnePositiveEigenvalue
        (Matrix.of fun i j => (F N).coeff (β + single i 1 + single j 1))) :
    (flaggedSkewSchurFin ℝ n lam mu a b).HasLorentzianNormalization
      (∑ r, (lam r - mu r)) := by
  apply (hasLorentzianNormalization_iff_coefficients _ _).mpr
  refine ⟨flaggedSkewSchurFin_isHomogeneous _ _ _ _ _ _, flagged_coeffs_nonneg lam mu a b,
    hs, ?_⟩
  intro β hβ
  apply hasAtMostOnePositiveEigenvalue_of_tendsto (hA := hi β hβ)
  intro i j
  exact hc (β + single i 1 + single j 1)

end FlaggedSkewSchur
