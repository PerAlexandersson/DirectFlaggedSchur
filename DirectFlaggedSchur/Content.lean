/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.FlagFilter

/-! # Tableau contents and polynomial support -/

public section

namespace FlaggedSkewSchur

open LatticePath MvPolynomial

variable {m n : ℕ}

private noncomputable def rowContent (s : Multiset ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ s.count (i.val + 1)

private theorem row_product_eq_monomial (s : Multiset ℕ) (h : ∀ x ∈ s, 1 ≤ x ∧ x ≤ n) :
    (s.map (finLetterWeight ℝ n)).prod = monomial (rowContent s) 1 := by
  induction s using Multiset.induction_on with
  | empty =>
    have hzero : (rowContent (0 : Multiset ℕ) : Fin n →₀ ℕ) = 0 := by
      ext i
      simp only [rowContent, Finsupp.coe_equivFunOnFinite_symm, Multiset.count_zero,
        Finsupp.zero_apply]
    simp [hzero, monomial_zero']
  | cons j s ih =>
    have hj := h j (Multiset.mem_cons_self _ _)
    have hs (x : ℕ) (hx : x ∈ s) := h x (Multiset.mem_cons_of_mem hx)
    cases j with
    | zero => exact (Nat.not_succ_le_zero 0 hj.1).elim
    | succ j =>
      have hjn : j < n := hj.2
      let k : Fin n := ⟨j, hjn⟩
      have hcount : rowContent (j.succ ::ₘ s) = Finsupp.single k 1 + rowContent s := by
        ext i
        have he : i.val + 1 = j.succ ↔ k = i := by
          constructor
          · intro h'
            exact Fin.ext (Nat.succ.inj h').symm
          · rintro rfl
            rfl
        simp only [rowContent, Finsupp.coe_equivFunOnFinite_symm, Finsupp.add_apply,
          Multiset.count_cons, Finsupp.single_apply, he, add_comm]
      rw [Multiset.map_cons, Multiset.prod_cons, ih hs, hcount, finLetterWeight, dite_eq_left hjn]
      change (monomial (Finsupp.single k 1) (1 : ℝ)) * monomial (rowContent s) 1 = _
      rw [monomial_mul_monomial, one_mul]

/-- The support consists of the contents of tableaux whose rows satisfy the flags. -/
theorem mem_support_iff_tableau (lam mu a b : Fin m → ℕ) (u : Fin n →₀ ℕ)
    (ha : ∀ i, 1 ≤ a i) (hb : ∀ i, b i ≤ n) :
    u ∈ (flaggedSkewSchurFin ℝ n lam mu a b).support ↔
      ∃ T ∈ flaggedTableaux lam mu a b, ∀ i : Fin n,
        u i = ∑ r, (T r : Multiset ℕ).count (i.val + 1) := by
  classical
  let c (T : ∀ r, Sym ℕ (lam r - mu r)) : Fin n →₀ ℕ := ∑ r, rowContent (T r)
  have hc (T : ∀ r, Sym ℕ (lam r - mu r)) (i : Fin n) :
      c T i = ∑ r, (T r : Multiset ℕ).count (i.val + 1) := by
    simp only [c, Finsupp.finsetSum_apply, rowContent, Finsupp.coe_equivFunOnFinite_symm]
  have hprod (T : ∀ r, Sym ℕ (lam r - mu r)) (hT : T ∈ flaggedTableaux lam mu a b) :
      (∏ r, ((T r : Multiset ℕ).map (finLetterWeight ℝ n)).prod) = monomial (c T) 1 := by
    change _ = monomial (∑ r, rowContent (T r)) 1
    rw [monomial_sum_one]
    apply Finset.prod_congr rfl
    intro r _
    apply row_product_eq_monomial
    intro x hx
    obtain ⟨hax, hxb⟩ := mem_tableau_bounds hT r x hx
    exact ⟨(ha r).trans hax, hxb.trans (hb r)⟩
  have hcoeff : (flaggedSkewSchurFin ℝ n lam mu a b).coeff u =
      ∑ T ∈ flaggedTableaux lam mu a b, if c T = u then 1 else 0 := by
    rw [flaggedSkewSchurFin, flaggedSkewSchur, coeff_sum]
    exact Finset.sum_congr rfl fun T hT ↦ by rw [hprod T hT, coeff_monomial]
  rw [MvPolynomial.mem_support_iff, hcoeff, ← Finset.sum_filter, Finset.sum_const,
    nsmul_one, Nat.cast_ne_zero, Finset.card_ne_zero]
  constructor
  · rintro ⟨T, hT⟩
    obtain ⟨hT, hu⟩ := Finset.mem_filter.mp hT
    exact ⟨T, hT, fun i ↦ (congrArg (fun v : Fin n →₀ ℕ ↦ v i) hu).symm.trans (hc T i)⟩
  · rintro ⟨T, hT, hu⟩
    refine ⟨T, Finset.mem_filter.mpr ⟨hT, Finsupp.ext ?_⟩⟩
    intro i
    exact (hc T i).trans (hu i).symm

end FlaggedSkewSchur
