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
  -- Among strips with the same value, cover the longest initial segment.
  have ex : ∃ N : ℕ, ∃ r, h v = h r ∧ ∀ a ∉ T r, P a < N :=
    ⟨univ.sup P + 1, v, rfl, fun a _ ↦ Nat.lt_succ_of_le (le_sup (f := P) (mem_univ a))⟩
  obtain ⟨r, hr, bound⟩ := Nat.find_spec ex
  refine ⟨r, hr, ?_⟩
  by_contra! hgap
  obtain ⟨j, hj, i, hi, hlt⟩ := hgap
  obtain ⟨a, ha, hA⟩ := (univ.filter fun k ↦ k ∉ T r).exists_max_image P
    ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  obtain ⟨b, hb, hB⟩ := (T r).exists_min_image P ⟨j, hj⟩
  have hmax (k : J) (hk : k ∉ T r) := hA k (mem_filter.mpr ⟨mem_univ _, hk⟩)
  have hba := (hB j hj).trans_lt (hlt.trans_le (hmax i hi))
  have ha' := (mem_filter.mp ha).2
  obtain ⟨u, hu, he⟩ := hm r a b ha' hb hba hmax hB
  refine Nat.find_min ex (bound a ha') ⟨u, hr.trans he, fun k hk ↦ ?_⟩
  rw [hu, mem_insert, mem_erase] at hk
  by_cases hkb : k = b
  · exact hkb.symm ▸ hba
  exact lt_of_le_of_ne (hmax k fun h ↦ hk (.inr ⟨hkb, h⟩))
    (fun h ↦ hk (.inl (hinj h)))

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
    by_cases hsub : T s ⊆ T r
    · exact (eq_of_subset_of_card_le hsub hcard.le).symm
    obtain ⟨b, hb, hb'⟩ := Finset.not_subset.mp hsub
    refine eq_of_subset_of_card_le (fun a ha ↦ ?_) hcard.ge
    by_contra ha'
    exact ha' ((hinj (le_antisymm (hs b hb a ha') (hr a ha b hb'))).symm ▸ hb)
  exact hvr.trans ((congrArg h (hT he)).trans hws.symm)

end FlaggedSkewSchur
