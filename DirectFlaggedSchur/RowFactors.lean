/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Diagram
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.Positivity

/-! # Row factors for the boundary penalties -/

public section

namespace FlaggedSkewSchur

variable {m w : ℕ}

local notation "z" N:max => (1 / ((N : ℝ) + 1))

/-- The factor for a cell whose letter has appeared by this cut. -/
@[expose] noncomputable def rowFactor (a b : Fin m → ℕ) (N k : ℕ) (r : Fin m) : ℝ :=
  if b r ≤ k then (z N)⁻¹ else if k < a r then z N else 1

/-- The row's penalty when no letter has appeared by this cut. -/
@[expose] noncomputable def rowConstant (lam mu b : Fin m → ℕ) (N k : ℕ) (r : Fin m) : ℝ :=
  (z N) ^ (if b r ≤ k then lam r - mu r else 0)

private theorem base_pos (N : ℕ) : 0 < z N := by positivity

/-- Each contribution from an individual cell is positive. -/
theorem rowFactor_pos (a b : Fin m → ℕ) (N k : ℕ) (r : Fin m) :
    0 < rowFactor a b N k r := by
  unfold rowFactor
  split
  · exact inv_pos.mpr (base_pos N)
  · split
    · exact base_pos N
    · exact zero_lt_one

/-- The part of the row penalty independent of the filling is positive. -/
theorem rowConstant_pos (lam mu b : Fin m → ℕ) (N k : ℕ) (r : Fin m) :
    0 < rowConstant lam mu b N k r :=
  pow_pos (base_pos N) _

/-- Weakly increasing flags give a factor system decreasing in the cell order. -/
theorem admissible_rowFactor (D : Finset (Cell m w)) (n : ℕ) (a b : Fin m → ℕ)
    (N : ℕ) (ha : Monotone a) (hb : Monotone b) (hab : a ≤ b) :
    Admissible D n (fun k x ↦ rowFactor a b N k x.1) := by
  intro k _
  refine ⟨fun x _ ↦ rowFactor_pos a b N k x.1, ?_⟩
  have hz : z N ≤ 1 :=
    (div_le_one (show 0 < (N : ℝ) + 1 by positivity)).mpr
      (le_add_of_nonneg_left (Nat.cast_nonneg N))
  have hi : 1 ≤ (z N)⁻¹ := (one_le_inv₀ (base_pos N)).mpr hz
  intro x _ y _ hxy
  change rowFactor a b N k y.1 ≤ rowFactor a b N k x.1
  by_cases hby : b y.1 ≤ k
  · have hbx := (hb hxy.1).trans hby
    simp only [rowFactor, ite_eq_left hby, ite_eq_left hbx, le_rfl]
  · by_cases hax : k < a x.1
    · have hbx : ¬ b x.1 ≤ k := not_le.mpr (hax.trans_le (hab x.1))
      have hay := hax.trans_le (ha hxy.1)
      simp only [rowFactor, ite_eq_right hby, ite_eq_right hbx,
        ite_eq_left hax, ite_eq_left hay, le_rfl]
    · by_cases hbx : b x.1 ≤ k
      · simp only [rowFactor, ite_eq_right hby, ite_eq_left hbx]
        split
        · exact hz.trans hi
        · exact hi
      · simp only [rowFactor, ite_eq_right hby, ite_eq_right hbx, ite_eq_right hax]
        split
        · exact hz
        · exact le_rfl

/-- The cut penalty of a row is its constant times one factor for each
letter that has appeared. -/
theorem rowPenalty_split (lam mu a b : Fin m → ℕ) (N k : ℕ) (r : Fin m)
    (hab : a ≤ b) (T : Sym ℕ (lam r - mu r)) :
    let v := mu r + ((T : Multiset ℕ).filter (· ≤ k)).card
    (1 / ((N : ℝ) + 1)) ^
        ((if b r ≤ k then lam r - v else 0) + (if k < a r then v - mu r else 0)) =
      rowConstant lam mu b N k r *
        rowFactor a b N k r ^ ((T : Multiset ℕ).filter (· ≤ k)).card := by
  intro v
  let c := ((T : Multiset ℕ).filter (· ≤ k)).card
  have hc : c ≤ lam r - mu r :=
    (Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq T.property
  have hsub : lam r - v = lam r - mu r - c := by
    change lam r - (mu r + c) = _
    lia
  have hv : v - mu r = c := Nat.add_sub_cancel_left _ _
  by_cases hb : b r ≤ k
  · have ha : ¬ k < a r := not_lt.mpr ((hab r).trans hb)
    simp only [rowConstant, rowFactor, ite_eq_left hb, ite_eq_right ha, add_zero, hsub, inv_pow]
    exact pow_sub₀ _ (base_pos N).ne' hc
  · by_cases ha : k < a r
    · simp only [rowConstant, rowFactor, ite_eq_right hb, ite_eq_left ha, zero_add,
        hv, c, pow_zero, one_mul]
    · simp only [rowConstant, rowFactor, ite_eq_right hb, ite_eq_right ha, add_zero,
        pow_zero, one_pow, mul_one]

end FlaggedSkewSchur
