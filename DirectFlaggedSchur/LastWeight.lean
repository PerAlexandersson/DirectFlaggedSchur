/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Prefix
import Mathlib.Algebra.BigOperators.Intervals

/-! # The weight of a filling joined with its last-letter cells -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ}

/-- Joining with the last letter adds exactly the cut factor on the prefix. -/
theorem fillWeight_joinLast {D S : Finset (Cell m w)} (hs : S ⊆ D)
    (q : Factors m w) (T : S → Fin n) :
    fillWeight q (joinLast D T) = cutFactor n q S * fillWeight q T := by
  let e (x : S) : D := ⟨x.val, hs x.property⟩
  have he : Function.Injective e := fun _ _ h ↦
    Subtype.ext (congrArg (fun y : D ↦ y.val) h)
  calc
    fillWeight q (joinLast D T) =
        ∏ x : S, q n x.val * ∏ k ∈ Ico (T x).val.succ n, q k x.val := by
      symm
      unfold fillWeight
      refine Fintype.prod_of_injective e he _ _ ?_ ?_
      · intro x hx
        have hS : x.val ∉ S := fun hxS ↦ hx ⟨⟨x.val, hxS⟩, Subtype.ext rfl⟩
        simp [joinLast, hS]
      · intro x
        have hjoin : joinLast D T (e x) = (T x).castSucc := by
          unfold joinLast
          exact dite_eq_left x.property
        rw [hjoin, Fin.val_castSucc, prod_Ico_succ_top (Nat.succ_le_of_lt (T x).isLt)]
        exact mul_comm _ _
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      exact congrArg (fun a : ℝ ↦ a * fillWeight q T) (Finset.prod_coe_sort S fun x ↦ q n x)

end FlaggedSkewSchur
