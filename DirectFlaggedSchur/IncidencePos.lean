/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Incidence
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Positivity of the incidence totals -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D : Finset (Cell m w)} {γ : Fin (n + 1) → ℕ} {q : Factors m w}

/-- Each middle cut has a lower neighbor of positive mass. -/
theorem leftTotal_pos (hD : Skew D) (hn : 0 < n) (hq : Admissible D (n + 1) q)
    (i : ↥(cutRank D γ 1)) : 0 < leftTotal q i := by
  obtain ⟨s, hs⟩ := lower_neighbor (r := 0) hD i
  unfold leftTotal
  refine sum_pos' (fun t _ ↦ mul_nonneg (edge_nonneg t i) (bottom_mass_pos hD hn hq t).le) ?_
  exact ⟨s, mem_univ _, mul_pos ((edge_pos_iff s i).mpr hs) (bottom_mass_pos hD hn hq s)⟩

/-- Each middle cut has an upper neighbor. -/
theorem rightTotal_pos (hD : Skew D) (hγ : (∑ i, γ i) + 2 = D.card)
    (i : ↥(cutRank D γ 1)) : 0 < rightTotal i := by
  obtain ⟨t, ht⟩ := upper_neighbor (r := 1) hD hγ (by decide) i
  unfold rightTotal
  exact sum_pos' (fun u _ ↦ edge_nonneg i u) ⟨t, mem_univ _, (edge_pos_iff i t).mpr ht⟩

/-- Each lower cut has a positive total weight through the middle cuts above it. -/
theorem down_pos (hD : Skew D) (hγ : (∑ i, γ i) + 2 = D.card)
    (s : ↥(cutRank D γ 0)) :
    0 < ∑ i : ↥(cutRank D γ 1), edge s i * rightTotal i := by
  obtain ⟨i, hi⟩ := upper_neighbor (r := 0) hD hγ (by decide) s
  refine sum_pos' (fun j _ ↦ mul_nonneg (edge_nonneg s j) (rightTotal_pos hD hγ j).le) ?_
  exact ⟨i, mem_univ _, mul_pos ((edge_pos_iff s i).mpr hi) (rightTotal_pos hD hγ i)⟩

/-- The total cut weight is positive when the middle rank is nonempty. -/
theorem cutWeight_pos [Nonempty ↥(cutRank D γ 1)] (hD : Skew D) (hn : 0 < n)
    (hq : Admissible D (n + 1) q) (hγ : (∑ i, γ i) + 2 = D.card) :
    0 < ∑ i : ↥(cutRank D γ 1), leftTotal q i * rightTotal i :=
  sum_pos (fun i _ ↦ mul_pos (leftTotal_pos hD hn hq i) (rightTotal_pos hD hγ i)) univ_nonempty

end FlaggedSkewSchur
