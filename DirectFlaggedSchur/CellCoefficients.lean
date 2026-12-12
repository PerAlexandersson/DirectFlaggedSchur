/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Diagram
public import DirectFlaggedSchur.LetterSlice
public import DirectFlaggedSchur.RowProduct
import DirectFlaggedSchur.DiagramRows
import DirectFlaggedSchur.RowEquiv
import all DirectFlaggedSchur.Content

/-! # The polynomial coefficients as ordinary cell filling sums -/

public section

namespace FlaggedSkewSchur

open Finset MvPolynomial LatticePath

variable {m w n : ℕ}

private theorem fillingSum_subtype (D : Finset (Cell m w)) (q : Factors m w)
    (γ : Fin n → ℕ) [DecidablePred (Semistandard (D := D) (n := n))] :
    fillingSum D q γ =
      ∑ T : {T : D → Fin n // Semistandard T},
        if multiplicity T.val = γ then fillWeight q T.val else 0 := by
  classical
  rw [← sum_subtype (p := Semistandard) (univ.filter (Semistandard (D := D) (n := n)))
    (by simp) (fun T ↦ if multiplicity T = γ then fillWeight q T else 0)]
  rw [sum_filter, fillingSum]
  apply sum_congr rfl
  intro T _
  by_cases hT : Semistandard T <;> simp [hT]

theorem ordinary_coeff (lam mu a b : Fin m → ℕ) (N : ℕ) (β : Fin n →₀ ℕ) :
    (directPolynomial lam mu a b n N).coeff β =
      ∑ T : ↥(flaggedTableaux lam mu (fun _ ↦ 1) (fun _ ↦ n)),
        if (fun i : Fin n ↦ ∑ r, (T.val r : Multiset ℕ).count (i.val + 1)) = ⇑β then
          directWeight lam mu a b n N T.val else 0 := by
  classical
  rw [directPolynomial, coeff_sum, ← sum_coe_sort]
  apply sum_congr rfl
  intro T _
  let c : Fin n →₀ ℕ := ∑ r, rowContent (T.val r)
  have he (i : Fin n) : c i = ∑ r, (T.val r : Multiset ℕ).count (i.val + 1) := by
    simp only [c, Finsupp.finsetSum_apply, rowContent, Finsupp.coe_equivFunOnFinite_symm]
  have hp : (∏ r, ((T.val r : Multiset ℕ).map (finLetterWeight ℝ n)).prod) = monomial c 1 := by
    unfold c
    rw [monomial_sum_one]
    apply prod_congr rfl
    intro r _
    exact row_product_eq_monomial _ (mem_tableau_bounds T.property r)
  rw [coeff_C_mul, hp, coeff_monomial, ← funext he]
  by_cases hc : c = β <;> simp [hc]

/-- The factor left outside the cell filling sum depends only on the flags,
the diagram and the parameter. In particular it is common to all letter requests. -/
theorem directPolynomial_coeff_fillingSum (lam mu a b : Fin m → ℕ)
    (hl : Antitone lam) (hm : Antitone mu) (hw : ∀ r, lam r ≤ w) (hab : a ≤ b)
    (hn : 0 < n) (N : ℕ) (β : Fin n →₀ ℕ) :
    (directPolynomial lam mu a b n N).coeff β =
      flagScale lam mu b n N * fillingSum (diagram lam mu w)
        (fun k x ↦ rowFactor a b N k x.1) (⇑β) := by
  classical
  obtain ⟨e, he⟩ := cellRows_equiv lam mu hl hm hw n hn
  rw [ordinary_coeff, fillingSum_subtype, mul_sum, ← Equiv.sum_comp e]
  apply sum_congr rfl
  intro T _
  have hc := funext (multiplicity_cellRows lam mu hw T.val)
  rw [he, ← hc, directWeight_cellRows lam mu a b hw hab]
  split <;> simp

open RealRooted.Lorentzian in
/-- The full marked estimate implies the required coefficient bound for each
parameter, including zero, and every ordinary quadratic slice. -/
theorem direct_slices_of_marked (h : WeightedMarkedTheorem) (lam mu a b : Fin m → ℕ)
    (hn : 0 < n) (hl : Antitone lam) (hm : Antitone mu)
    (ha : Monotone a) (hb : Monotone b) (hab : a ≤ b) (N : ℕ) (β : Fin n →₀ ℕ)
    (hβ : (∑ i, β i) + 2 = ∑ r, (lam r - mu r)) :
    HasAtMostOnePositiveEigenvalue (Matrix.of fun i j ↦
      (directPolynomial lam mu a b n N).coeff (β + Finsupp.single i 1 + Finsupp.single j 1)) := by
  let w := univ.sup lam
  have hw (r : Fin m) : lam r ≤ w := le_sup (mem_univ r)
  have hc : (∑ i, β i) + 2 = (diagram lam mu w).card :=
    hβ.trans (card_diagram lam mu hw).symm
  have hM := h hn _ (skew_diagram lam mu hl hm) _
    (admissible_rowFactor (diagram lam mu w) n a b N ha hb hab) (⇑β) hc
  have H := hM.letters (flagScale_pos lam mu b n N)
  convert H using 1
  apply Matrix.ext
  intro i j
  rw [Matrix.of_apply, Matrix.of_apply,
    directPolynomial_coeff_fillingSum lam mu a b hl hm hw hab hn]
  congr 2
  funext t
  simp only [Finsupp.add_apply, Pi.add_apply, extra, Finsupp.single_apply, eq_comm]

end FlaggedSkewSchur
