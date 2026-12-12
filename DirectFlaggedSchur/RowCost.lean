/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Data.Multiset.Filter
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.ByContra

/-!
# Row costs and flag bounds

The cut costs of a row all vanish exactly when every letter lies between
the lower and upper flags.
-/

public section

namespace FlaggedSkewSchur

/-- The two row costs detect letters below the lower flag and above the upper flag. -/
theorem rowCost_eq_zero_iff (s : Multiset ℕ) {lam mu a b n : ℕ}
    (hs : s.card = lam - mu) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ n)
    (ho : ∀ x ∈ s, 1 ≤ x ∧ x ≤ n) :
    (∀ k ∈ Finset.Ico 1 n,
      (if b ≤ k then lam - (mu + (s.filter (· ≤ k)).card) else 0) +
      (if k < a then mu + (s.filter (· ≤ k)).card - mu else 0) = 0) ↔
    ∀ x ∈ s, a ≤ x ∧ x ≤ b := by
  constructor
  · intro h x hx
    obtain ⟨hx₁, hxn⟩ := ho x hx
    constructor
    · by_contra hlo
      have hxa : x < a := Nat.lt_of_not_ge hlo
      have hk : x ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨hx₁, by lia⟩
      have hc := h x hk
      have hp : 0 < (s.filter (· ≤ x)).card :=
        Multiset.card_pos_iff_exists_mem.mpr ⟨x, Multiset.mem_filter.mpr ⟨hx, le_rfl⟩⟩
      simp only [ite_eq_right (show ¬ b ≤ x by lia), ite_eq_left hxa, Nat.add_sub_cancel_left,
        zero_add] at hc
      lia
    · by_contra hhi
      have hbx : b < x := Nat.lt_of_not_ge hhi
      have hk : b ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨by lia, by lia⟩
      have hc := h b hk
      have hne : s.filter (· ≤ b) ≠ s := fun he ↦ hhi (Multiset.filter_eq_self.mp he x hx)
      have hlt : (s.filter (· ≤ b)).card < s.card :=
        Multiset.card_lt_card (lt_of_le_of_ne (Multiset.filter_le _ _) hne)
      simp only [ite_eq_left (le_rfl : b ≤ b), ite_eq_right (not_lt.mpr hab), add_zero] at hc
      lia
  · intro h k _
    have hupper : (if b ≤ k then lam - (mu + (s.filter (· ≤ k)).card) else 0) = 0 := by
      split
      · rename_i hbk
        rw [Multiset.filter_eq_self.mpr fun x hx ↦ (h x hx).2.trans hbk, hs]
        lia
      · rfl
    have hlower : (if k < a then mu + (s.filter (· ≤ k)).card - mu else 0) = 0 := by
      split
      · rename_i hka
        rw [Multiset.filter_eq_nil.mpr fun x hx ↦ not_le.mpr (hka.trans_le (h x hx).1),
          Multiset.card_zero, add_zero, Nat.sub_self]
      · rfl
    rw [hupper, hlower]

end FlaggedSkewSchur
