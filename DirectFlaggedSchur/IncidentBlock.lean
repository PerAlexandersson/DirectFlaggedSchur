/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.CornerKernel
import DirectFlaggedSchur.SingleNeighbor
import DirectFlaggedSchur.DominoFactor
import DirectFlaggedSchur.IncidencePos

/-! # The local comparisons at incident cuts -/

public section

namespace FlaggedSkewSchur

open Finset Matrix

variable {m w n : ℕ} {D : Finset (Cell m w)} {γ : Fin (n + 1) → ℕ}

/-- The outer corner at an upper endpoint corresponding to a middle cut. -/
@[expose] noncomputable def outerRequest (t : ↥(cutRank D γ 2)) (i : ↥(cutRank D γ 1)) :
    Option (Request t.val n) := by
  classical
  exact if h : i.val ⊆ t.val then some (.inr (outerCorner i t h)) else none

/-- Removing the outer cell removes its factor at the last cut. -/
@[expose] noncomputable def outerScale (q : Factors m w)
    (t : ↥(cutRank D γ 2)) (i : ↥(cutRank D γ 1)) : ℝ := by
  classical
  exact if h : i.val ⊆ t.val then (q n (stepCell i t h))⁻¹ else 1

/-- The inner corner at a lower endpoint corresponding to a middle cut. -/
@[expose] noncomputable def innerRequest (s : ↥(cutRank D γ 0)) (i : ↥(cutRank D γ 1)) :
    Option (Request (D \ s.val) 1) := by
  classical
  exact if h : s.val ⊆ i.val then some (.inr (innerCorner s i h)) else none

/-- The weighted outer-corner switch matrix is symmetric. -/
theorem outerSwitch_symm (q : Factors m w) (t : ↥(cutRank D γ 2)) :
    (switchMatrix edge (fun i ↦ edge i t) (lowerMass q) (fun s ↦ rankSwitch s t)).IsSymm :=
  switchMatrix_symm edge (fun i ↦ edge i t) (lowerMass q) (fun s ↦ rankSwitch s t)
    (fun s i ↦ rankSwitch_twice s t i) (fun s i ↦ edge_switch s t i)

/-- The inner-corner switch matrix is symmetric. -/
theorem innerSwitch_symm (s : ↥(cutRank D γ 0)) :
    (switchMatrix (fun t i ↦ edge i t) (edge s) (fun _ ↦ 1) (rankSwitch s)).IsSymm := by
  apply switchMatrix_symm _ _ _ _ (fun t i ↦ rankSwitch_twice s t i)
  intro t i
  simpa only [mul_comm] using edge_switch s t i

private theorem twice_none_right {U : Finset (Cell m w)} {k : ℕ}
    (q : Factors m w) (η : Fin k → ℕ) (a : Option (Request U k)) :
    twice U q η a none = 0 := by
  cases a <;> rfl

private theorem outer_incident {q : Factors m w} (hn : 0 < n) (hq : Admissible D (n + 1) q)
    (t : ↥(cutRank D γ 2)) (a : Request D (n + 1)) (i : ↥(cutRank D γ 1)) :
    edge i t * leftOnce q γ i.val a =
      cutFactor n q t.val *
        twice t.val q (γ ∘ Fin.castSucc) (onLeft t.val a) (outerRequest t i) *
          outerScale q t i := by
  classical
  by_cases hit : i.val ⊆ t.val
  · have htD := (mem_cutRank.mp t.property).1.1.1
    have he := erase_stepCell i t hit
    have ho := (twice_onLeft_outer htD q γ (outerCorner i t hit) rfl a).trans
      (congrArg (fun U : Finset (Cell m w) ↦
        once U q (γ ∘ Fin.castSucc) (onLeft U a)) he)
    have hcut := (congrArg (cutFactor n q) he).symm.trans
      (cutFactor_erase hq htD hn (stepCell_mem i t hit))
    rw [outerRequest, dite_eq_left hit, outerScale, dite_eq_left hit, edge, ite_eq_left hit,
      one_mul, ho, leftOnce, hcut]
    ac_rfl
  · simp [edge, hit, outerRequest, outerScale, twice_none_right]

private theorem inner_incident (q : Factors m w) (s : ↥(cutRank D γ 0))
    (a : Request D (n + 1)) (i : ↥(cutRank D γ 1)) :
    edge s i * rightOnce q γ i.val a =
      twice (D \ s.val) q (fun _ : Fin 1 ↦ γ (Fin.last n))
        (onRight s.val a) (innerRequest s i) := by
  classical
  by_cases hsi : s.val ⊆ i.val
  · have hi := (twice_onRight_inner q γ (innerCorner s i hsi) rfl a).trans
      (congrArg (fun U : Finset (Cell m w) ↦ rightOnce q γ U a) (insert_stepCell s i hsi))
    rw [innerRequest, dite_eq_left hsi, edge, ite_eq_left hsi, one_mul, hi]
  · simp [edge, hsi, innerRequest, twice_none_right]

/-- The local comparison at an upper endpoint follows from entrywise
comparison with its outer-corner marked matrix. -/
theorem leftLocalBlock {q : Factors m w} (hD : Skew D) (hn : 0 < n)
    (hq : Admissible D (n + 1) q)
    (t : ↥(cutRank D γ 2)) (h : MarkedBound t.val q (γ ∘ Fin.castSucc))
    (hK : ∀ i j, i ≠ j →
      switchMatrix edge (fun i ↦ edge i t) (lowerMass q) (fun s ↦ rankSwitch s t) i j =
        outerScale q t i * (cutFactor n q t.val *
          twice t.val q (γ ∘ Fin.castSucc) (outerRequest t i) (outerRequest t j)) *
          outerScale q t j)
    (hdiag : ∀ i,
      switchMatrix edge (fun i ↦ edge i t) (lowerMass q) (fun s ↦ rankSwitch s t) i i ≤
        outerScale q t i * (cutFactor n q t.val *
          twice t.val q (γ ∘ Fin.castSucc) (outerRequest t i) (outerRequest t i)) *
          outerScale q t i)
    (x : Request D (n + 1) → ℝ) :
    LocalBlock edge (fun i ↦ edge i t) (lowerMass q) (leftTotal q)
      (fun i ↦ leftEval q γ i x) (fun s ↦ rankSwitch s t)
      (x ⬝ᵥ leftBlock q γ t *ᵥ x) := by
  have htD := (mem_cutRank.mp t.property).1.1.1
  have hp : 0 < ∑ i : ↥(cutRank D γ 1), edge i t * leftTotal q i := by
    obtain ⟨i, hi⟩ := lower_neighbor (r := 1) hD t
    refine sum_pos' (fun j _ ↦ mul_nonneg (edge_nonneg j t) (leftTotal_pos hD hn hq j).le) ?_
    exact ⟨i, mem_univ _, mul_pos ((edge_pos_iff i t).mpr hi) (leftTotal_pos hD hn hq i)⟩
  exact localBlock_of_side h edge (fun i ↦ edge i t) (lowerMass q) (leftTotal q)
    (fun s ↦ rankSwitch s t) (leftBlock q γ t) (fun i ↦ leftOnce q γ i.val) x
    (fun _ ↦ rfl) hp (outerSwitch_symm q t) (leftBlock_symm t) (onLeft t.val) (outerRequest t)
    (cutFactor n q t.val) (outerScale q t) (cutFactor_pos hq htD hn).le (fun _ _ ↦ rfl)
    (outer_incident hn hq t) hK hdiag

/-- The local comparison at a lower endpoint follows from entrywise
comparison with its inner-corner marked matrix. -/
theorem rightLocalBlock (hD : Skew D) (hγ : (∑ i, γ i) + 2 = D.card) (q : Factors m w)
    (s : ↥(cutRank D γ 0)) (h : MarkedBound (D \ s.val) q (fun _ : Fin 1 ↦ γ (Fin.last n)))
    (hK : ∀ i j, i ≠ j →
      switchMatrix (fun t i ↦ edge i t) (edge s) (fun _ ↦ 1) (rankSwitch s) i j =
        twice (D \ s.val) q (fun _ : Fin 1 ↦ γ (Fin.last n))
          (innerRequest s i) (innerRequest s j))
    (hdiag : ∀ i,
      switchMatrix (fun t i ↦ edge i t) (edge s) (fun _ ↦ 1) (rankSwitch s) i i ≤
        twice (D \ s.val) q (fun _ : Fin 1 ↦ γ (Fin.last n))
          (innerRequest s i) (innerRequest s i))
    (x : Request D (n + 1) → ℝ) :
    LocalBlock (fun t i ↦ edge i t) (edge s) (fun _ ↦ 1) rightTotal
      (fun i ↦ rightEval q γ i x) (rankSwitch s) (x ⬝ᵥ rightBlock q γ s *ᵥ x) := by
  refine localBlock_of_side h (fun t i ↦ edge i t) (edge s) (fun _ ↦ 1) rightTotal
    (rankSwitch s) (rightBlock q γ s) (fun i ↦ rightOnce q γ i.val) x
    (fun _ ↦ by simp [rightTotal]) (down_pos hD hγ s) (innerSwitch_symm s) (rightBlock_symm s)
    (onRight s.val) (innerRequest s) 1 (fun _ ↦ 1) zero_le_one ?_ ?_ ?_ ?_
  · intro a b
    rw [one_mul]
    rfl
  · intro a i
    simpa only [one_mul, mul_one] using inner_incident q s a i
  · intro i j hne
    simpa only [one_mul, mul_one] using hK i j hne
  · intro i
    simpa only [one_mul, mul_one] using hdiag i

end FlaggedSkewSchur
