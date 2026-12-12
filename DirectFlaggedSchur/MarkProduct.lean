/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Prefix
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! # Cut factors contributed by inner marks -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w : ℕ}

/-- The product of the mark factors at the inner-mark cells. -/
@[expose] noncomputable def innerWeight (n : ℕ) (q : Factors m w)
    (A : Finset (Cell m w)) : ℝ :=
  ∏ x ∈ A, markFactor n q true x

/-- At the last cut, the inner marks and left-shape cells contribute a single
cut factor on their disjoint union. -/
theorem innerWeight_cut {A U : Finset (Cell m w)} (n : ℕ) (hn : 0 < n)
    (q : Factors m w) (hd : Disjoint A U) :
    innerWeight (n + 1) q A * cutFactor n q U =
      cutFactor n q (A ∪ U) * innerWeight n q A := by
  have hstep (x : Cell m w) : markFactor (n + 1) q true x = markFactor n q true x * q n x :=
    Finset.prod_Ico_succ_top (show 1 ≤ n from hn) (fun k ↦ q k x)
  unfold innerWeight cutFactor
  simp_rw [hstep, Finset.prod_mul_distrib]
  rw [Finset.prod_union hd]
  ac_rfl

/-- Admissibility for a longer alphabet implies admissibility at the earlier cuts. -/
theorem Admissible.of_le {D : Finset (Cell m w)} {n n' : ℕ} {q : Factors m w}
    (hq : Admissible D n q) (hn : n' ≤ n) : Admissible D n' q := by
  intro k hk
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hk
  exact hq k (Finset.mem_Ico.mpr ⟨hlo, hhi.trans_le hn⟩)

/-- A cut factor over a subdiagram has positive weight under admissible factors. -/
theorem cutFactor_pos {D S : Finset (Cell m w)} {n : ℕ} {q : Factors m w}
    (hq : Admissible D (n + 1) q) (hS : S ⊆ D) (hn : 0 < n) :
    0 < cutFactor n q S := by
  unfold cutFactor
  refine Finset.prod_pos fun x hx ↦ ?_
  exact (hq n (Finset.mem_Ico.mpr ⟨hn, Nat.lt_succ_self n⟩)).1 x (hS hx)

end FlaggedSkewSchur
