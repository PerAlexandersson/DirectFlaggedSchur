/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.SplitCounts
import DirectFlaggedSchur.UnionFillings
import DirectFlaggedSchur.ShortComparison
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod

/-! # Factorization of ordinary fillings with reserved tall cells -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D A S : Finset (Cell m w)} {γ : Fin n → ℕ} {Z : Finset (Fin n)}

private theorem col_le {T : A → Fin n} (ht : Semistandard T) {x y : A}
    (hc : x.val.2 = y.val.2) (hr : x.val.1 ≤ y.val.1) : T x ≤ T y := by
  rcases hr.eq_or_lt with he | h
  · exact le_of_eq (congrArg T (Subtype.ext (Prod.ext he hc)))
  · exact ((ht x y).2 hc h).le

private theorem split_valid_iff (hD : Skew D) (ht : Tight D γ Z)
    (hl : ∀ z ∈ Z, (tallCols D Z.card).card ≤ γ z)
    (ha : A ⊆ tall D Z.card) (hd : Disjoint (short D Z.card) A) (he : S = short D Z.card ∪ A)
    (F : S → Fin n) :
    let U := (unionFillingsEquiv hd he F).1
    let T := (unionFillingsEquiv hd he F).2
    Semistandard F ∧ multiplicity F = γ ↔
      (Semistandard U ∧ multiplicity U = shortContent D γ Z) ∧
        (Semistandard T ∧ multiplicity T = tallContent D γ Z) := by
  intro U T
  have hdif (x : ↥(short D Z.card)) (y : A) : x.val.2 ≠ y.val.2 := by
    intro hy
    exact (mem_tall.mp (ha y.property)).2.not_ge (hy ▸ (mem_short.mp x.property).2)
  have heq := semistandard_union_iff hd he F hdif
  constructor
  · rintro ⟨hf, hm⟩
    obtain ⟨hu, ht', _⟩ := heq.mp hf
    obtain ⟨hu', ht''⟩ := ht.split_counts ha ht' ((multiplicity_union hd he F).symm.trans hm)
    exact ⟨⟨hu, hu'⟩, ht', ht''⟩
  · rintro ⟨⟨hu, hmu⟩, ⟨hv, hmv⟩⟩
    refine ⟨heq.mpr ⟨hu, hv, ?_⟩, ?_⟩
    · have hU := short_letters hmu
      have hT := tall_letters ha hv hmv
      intro x y hr
      constructor
      · intro hc
        obtain ⟨z, he', hz, hv'⟩ := tall_above_of_le hD Z ha hu hU hT (ha y.property)
          (y := x) ⟨hr.le, hc⟩
        exact hv'.trans (col_le hv he' hz)
      · intro hc
        obtain ⟨z, he', hz, hv'⟩ := tall_below_of_le hD Z ha hu hU hT (ha y.property)
          (y := x) ⟨hr.ge, hc⟩
        exact (col_le hv he'.symm hz).trans hv'
    · rw [multiplicity_union hd he F]
      exact (congrArg₂ (· + ·) hmu hmv).trans (short_add_tall hl)

/-- A tight set determines the two contents even when cells have been
removed from tall columns. The product uses the original cell factors. -/
theorem fillingSum_split (hD : Skew D) (ht : Tight D γ Z)
    (hl : ∀ z ∈ Z, (tallCols D Z.card).card ≤ γ z)
    (ha : A ⊆ tall D Z.card) (he : S = short D Z.card ∪ A) (q : Factors m w) :
    fillingSum S q γ =
      fillingSum (short D Z.card) q (shortContent D γ Z) * fillingSum A q (tallContent D γ Z) := by
  classical
  have hd := (short_disjoint_tall D Z.card).mono_right ha
  unfold fillingSum
  rw [sum_mul]
  simp only [mul_sum]
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (unionFillingsEquiv hd he)
  intro F
  have heq := split_valid_iff hD ht hl ha hd he F
  dsimp only at heq
  simp only [heq, fillWeight_union hd he q F]
  split_ifs <;> first | rfl | grind

end FlaggedSkewSchur
