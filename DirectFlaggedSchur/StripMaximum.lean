/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.ColumnOrder
import Mathlib.Data.Finset.Max

/-! # Moving a strip to the initial segment -/

public section

namespace FlaggedSkewSchur

open Finset

/-- Move a strip to the first columns in priority order, preserving its value.
The first missed priority strictly decreases at every exchange. -/
theorem initial_strip {V J : Type} [Finite J] [DecidableEq J]
    (P : J → ℕ) (hinj : Function.Injective P) (T : V → Finset J) (h : V → ℝ)
    (hm : ∀ v i j, i ∉ T v → j ∈ T v → P j < P i →
      (∀ a ∉ T v, P a ≤ P i) → (∀ b ∈ T v, P j ≤ P b) →
      ∃ u, T u = insert i ((T v).erase j) ∧ h v = h u) (v : V) :
    ∃ r, h v = h r ∧ ∀ j ∈ T r, ∀ i ∉ T r, P i ≤ P j := by
  classical
  let _ : Fintype J := Fintype.ofFinite J
  suffices ∀ N : ℕ, (∀ a ∉ T v, P a < N) →
      ∃ r, h v = h r ∧ ∀ j ∈ T r, ∀ i ∉ T r, P i ≤ P j from
    this (univ.sup P + 1) fun a _ ↦ Nat.lt_succ_of_le (le_sup (f := P) (mem_univ a))
  intro N
  induction N generalizing v with
  | zero =>
    exact fun bound ↦ ⟨v, rfl, fun _ _ i hi ↦ ((Nat.not_lt_zero _) (bound i hi)).elim⟩
  | succ N ih =>
    intro bound
    by_cases done : ∀ j ∈ T v, ∀ i ∉ T v, P i ≤ P j
    · exact ⟨v, rfl, done⟩
    push Not at done
    obtain ⟨j, hj, i, hi, hlt⟩ := done
    obtain ⟨a, ha, hA⟩ := (univ.filter fun k ↦ k ∉ T v).exists_max_image P
      ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    obtain ⟨b, hb, hB⟩ := (T v).exists_min_image P ⟨j, hj⟩
    have hmax (k : J) (hk : k ∉ T v) := hA k (mem_filter.mpr ⟨mem_univ _, hk⟩)
    have hba := (hB j hj).trans_lt (hlt.trans_le (hmax i hi))
    have ha' := (mem_filter.mp ha).2
    obtain ⟨u, hu, he⟩ := hm v a b ha' hb hba hmax hB
    have nextBound (k : J) (hk : k ∉ T u) : P k < N := by
      refine lt_of_lt_of_le ?_ (Nat.le_of_lt_succ (bound a ha'))
      rw [hu, mem_insert, mem_erase] at hk
      by_cases hkb : k = b
      · exact hkb.symm ▸ hba
      exact lt_of_le_of_ne (hmax k fun h ↦ hk (.inr ⟨hkb, h⟩))
        (fun h ↦ hk (.inl (hinj h)))
    obtain ⟨r, hr, hinit⟩ := ih u nextBound
    exact ⟨r, he.trans hr, hinit⟩

/-- If every improving exchange of the largest omitted and smallest selected
columns can preserve a function's value, that function is constant. -/
theorem constant_of_exchange {V J : Type} [Finite V] [Finite J] [DecidableEq J]
    (P : J → ℕ) (hinj : Function.Injective P) (T : V → Finset J)
    (hT : Function.Injective T) (d : ℕ) (hd : ∀ v, (T v).card = d) (h : V → ℝ)
    (hm : ∀ v i j, i ∉ T v → j ∈ T v → P j < P i →
      (∀ a ∉ T v, P a ≤ P i) → (∀ b ∈ T v, P j ≤ P b) →
      ∃ u, T u = insert i ((T v).erase j) ∧ h v = h u) :
    ∀ v w, h v = h w := by
  intro v w
  obtain ⟨r, hvr, hr⟩ := initial_strip P hinj T h hm v
  obtain ⟨s, hws, hs⟩ := initial_strip P hinj T h hm w
  have hcard : (T r).card = (T s).card := (hd r).trans (hd s).symm
  have he : T r = T s := by
    refine eq_of_subset_of_card_le ?_ hcard.ge
    intro a ha
    by_contra hna
    have hns : ¬ T s ⊆ T r := by
      intro hsub
      exact hna (by rwa [eq_of_subset_of_card_le hsub hcard.le])
    obtain ⟨b, hb⟩ := sdiff_nonempty.mpr hns
    obtain ⟨hbS, hbR⟩ := mem_sdiff.mp hb
    have hab := hinj (le_antisymm (hs b hbS a hna) (hr a ha b hbR))
    exact hna (hab.symm ▸ hbS)
  exact hvr.trans ((congrArg h (hT he)).trans hws.symm)

end FlaggedSkewSchur
