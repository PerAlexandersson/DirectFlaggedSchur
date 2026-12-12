/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.ColumnOrder
import Mathlib.Data.Finset.Max

/-! # Connectivity by maximal-priority exchanges -/

public section

namespace FlaggedSkewSchur

open Finset

/-- If every improving exchange of the largest omitted and smallest selected
columns can preserve a function's value, that function is constant. -/
theorem constant_of_exchange {V J : Type} [Finite V] [Finite J] [DecidableEq J]
    (P : J → ℕ) (hinj : Function.Injective P) (T : V → Finset J)
    (hT : Function.Injective T) (d : ℕ) (hd : ∀ v, (T v).card = d) (h : V → ℝ)
    (hm : ∀ v i j, i ∉ T v → j ∈ T v → P j < P i →
      (∀ a ∉ T v, P a ≤ P i) → (∀ b ∈ T v, P j ≤ P b) →
      ∃ u, T u = insert i ((T v).erase j) ∧ h v = h u) :
    ∀ v w, h v = h w := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype J := Fintype.ofFinite J
  let score (v : V) := ∑ j ∈ T v, P j
  have maximal (v : V) :
      ∃ r, h v = h r ∧ ∀ j ∈ T r, ∀ i ∉ T r, P i ≤ P j := by
    let F := univ.filter fun r ↦ h v = h r
    obtain ⟨r, hr, hmax⟩ := F.exists_max_image score
      ⟨v, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    have hvr := (mem_filter.mp hr).2
    refine ⟨r, hvr, fun j hj i hi ↦ ?_⟩
    by_contra hn
    let A := univ.filter fun a ↦ a ∉ T r
    obtain ⟨a, ha, hA⟩ := A.exists_max_image P ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    obtain ⟨b, hb, hB⟩ := (T r).exists_min_image P ⟨j, hj⟩
    have ha' (k : J) (hk : k ∉ T r) : P k ≤ P a :=
      hA k (mem_filter.mpr ⟨mem_univ _, hk⟩)
    have hlt : P b < P a := (hB j hj).trans_lt ((lt_of_not_ge hn).trans_le (ha' i hi))
    have haT : a ∉ T r := (mem_filter.mp ha).2
    obtain ⟨s, hs, hrs⟩ := hm r a b haT hb hlt ha' hB
    have hsF : s ∈ F := mem_filter.mpr ⟨mem_univ _, hvr.trans hrs⟩
    have hsmax := hmax s hsF
    have he : score s = P a + ∑ k ∈ (T r).erase b, P k := by
      change (∑ k ∈ T s, P k) = _
      rw [hs, sum_insert (fun hk ↦ haT (erase_subset _ _ hk))]
    have hscore : (∑ k ∈ (T r).erase b, P k) + P b = score r :=
      sum_erase_add (T r) P hb
    lia
  intro v w
  obtain ⟨r, hvr, hr⟩ := maximal v
  obtain ⟨s, hws, hs⟩ := maximal w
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
