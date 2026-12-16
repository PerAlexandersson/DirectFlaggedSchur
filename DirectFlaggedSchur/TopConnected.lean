/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.TopMove
public import DirectFlaggedSchur.Greedy
import DirectFlaggedSchur.StripMaximum
import DirectFlaggedSchur.StripHeights
import DirectFlaggedSchur.StripCorners

/-! # Connectivity of the upper two ranks unless a tight set splits off columns -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D S : Finset (Cell m w)} {γ : Fin (n + 1) → ℕ}

/-- Connectivity through shared middle vertices, expressed by constant functions. -/
@[expose] def TopConnected (D : Finset (Cell m w)) (γ : Fin (n + 1) → ℕ) : Prop :=
  ∀ h : ↥(cutRank D γ 2) → ℝ,
    (∀ s : ↥(cutRank D γ 1), ∀ t u : ↥(cutRank D γ 2),
      s.val ⊆ t.val → s.val ⊆ u.val → h t = h u) → ∀ t u, h t = h u

/-- A saturated set of letters with at least one nonempty short column. -/
@[expose] def TightSplit (D : Finset (Cell m w)) {k : ℕ} (β : Fin k → ℕ) : Prop :=
  ∃ W : Finset (Fin k), (∑ z ∈ W, β z) = ∑ j, min W.card (height D j) ∧
    ∃ i, 0 < height D i ∧ height D i ≤ W.card

private theorem strip_image_erase (hs : Strip S) {y : Cell m w} (hy : y ∈ S) :
    (S.erase y).image Prod.snd = (S.image Prod.snd).erase y.2 := by
  apply Subset.antisymm _ (erase_image_subset_image_erase _ _ _)
  intro j hj
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hj
  obtain ⟨hne, hz⟩ := mem_erase.mp hz
  exact mem_erase.mpr ⟨fun h ↦ hne (hs _ hz _ hy h), mem_image_of_mem _ hz⟩

/-- Exchange the omitted column of highest priority with the selected column
of lowest priority. Failure to realize the middle vertex forces a tight split. -/
private theorem exchange_unblocked (hD : Skew D) (hγ : (∑ i, γ i) + 2 = D.card)
    (hnt : ∀ W, Fin.last n ∈ W → Tight D γ W → ∀ i, 0 < height D i → height D i < W.card → False)
    (t : ↥(cutRank D γ 2)) (i j : Fin w) (hi : i ∉ selected t) (hj : j ∈ selected t)
    (hji : priority D j < priority D i) (hmax : ∀ a ∉ selected t, priority D a ≤ priority D i)
    (hmin : ∀ b ∈ selected t, priority D j ≤ priority D b) :
    ∃ u : ↥(cutRank D γ 2), selected u = insert i ((selected t).erase j) ∧
      ∃ s : ↥(cutRank D γ 1), s.val ⊆ t.val ∧ s.val ⊆ u.val := by
  obtain ⟨ht, _⟩ := mem_cutRank.mp t.property
  obtain ⟨hs, hc⟩ := top_strip hγ t
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hj
  have hp : 0 < height D i := by
    have hh : 0 < height D y.2 :=
      card_pos.mpr ⟨y, mem_filter.mpr ⟨(mem_sdiff.mp hy).1, rfl⟩⟩
    exact hh.trans_le (le_of_not_gt fun h ↦ hji.not_ge (priority_lt_of_height D h).le)
  obtain ⟨x, hx, rfl⟩ := outer_of_omitted hD ht.1 hs hi hp hmax
  have hf := (strip_erase_fits_or_last_tight ht.1.1 hs hx.1 hi hmax γ hc.symm ht.2.1).resolve_right
    (fun ⟨W, hm, hw, he⟩ ↦ hnt W hm he x.2 hp hw)
  have hm := middle_of_outer t hx hf
  have hev := sdiff_erase (t := t.val) (ht.1.1 hx.1)
  have hy' : y ∈ D \ t.val.erase x := hev.symm ▸ mem_insert_of_mem hy
  have hm' : ∀ z ∈ D \ t.val.erase x, priority D y.2 ≤ priority D z.2 := by
    rw [hev]
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hji.le
    · exact hmin _ (mem_image_of_mem _ hz)
  have hu := top_of_minimum hD hγ hm (strip_erase ht.1.1 hs hx.1 hi) hy' hm'
  refine ⟨⟨_, hu⟩, ?_, ⟨_, hm⟩, erase_subset _ _, subset_insert _ _⟩
  have hxy : x ≠ y := fun he ↦ hji.ne (he ▸ rfl)
  change ((D \ insert y (t.val.erase x)).image Prod.snd) = _
  rw [sdiff_insert, hev, erase_insert_of_ne hxy, image_insert, strip_image_erase hs hy]
  rfl

/-- A function constant on the upper neighbors of each middle vertex is
constant on the top rank unless factorization applies. -/
private theorem connected_unblocked (hD : Skew D) (hγ : (∑ i, γ i) + 2 = D.card)
    (hnt : ∀ W, Fin.last n ∈ W → Tight D γ W → ∀ i, 0 < height D i → height D i < W.card → False)
    (h : ↥(cutRank D γ 2) → ℝ)
    (he : ∀ s : ↥(cutRank D γ 1), ∀ t u : ↥(cutRank D γ 2),
      s.val ⊆ t.val → s.val ⊆ u.val → h t = h u) : ∀ t u, h t = h u := by
  apply constant_of_exchange (priority D) (priority_injective D) selected
    (selected_injective hγ) _ (selected_card hγ)
  intro t i j hi hj hji hmax hmin
  obtain ⟨u, hu, s, ht, hsu⟩ := exchange_unblocked hD hγ hnt t i j hi hj hji hmax hmin
  exact ⟨u, hu, he s t u ht hsu⟩

/-- A blocked strip move forces a tight set containing the last letter
and a nonempty column shorter than the size of that set. -/
theorem tight_of_not_topConnected (hD : Skew D) (hγ : (∑ i, γ i) + 2 = D.card)
    (hc : ¬ TopConnected D γ) :
    ∃ Z : Finset (Fin (n + 1)), Tight D γ Z ∧ Fin.last n ∈ Z ∧
      ∃ i, 0 < height D i ∧ height D i < Z.card := by
  by_contra hn
  exact hc (connected_unblocked hD hγ fun Z hz ht i hp hi ↦ hn ⟨Z, ht, hz, i, hp, hi⟩)

/-- Exchange the omitted column of highest priority with the selected column
of lowest priority. Failure to realize the middle vertex forces a tight split. -/
theorem top_exchange (hD : Skew D) (hγ : (∑ i, γ i) + 2 = D.card) (hnt : ¬ TightSplit D γ)
    (t : ↥(cutRank D γ 2)) (i j : Fin w) (hi : i ∉ selected t) (hj : j ∈ selected t)
    (hji : priority D j < priority D i) (hmax : ∀ a ∉ selected t, priority D a ≤ priority D i)
    (hmin : ∀ b ∈ selected t, priority D j ≤ priority D b) :
    ∃ u : ↥(cutRank D γ 2), selected u = insert i ((selected t).erase j) ∧
      ∃ s : ↥(cutRank D γ 1), s.val ⊆ t.val ∧ s.val ⊆ u.val := by
  exact exchange_unblocked hD hγ (fun W _ he i hp hw ↦ hnt ⟨W, he, i, hp, hw.le⟩)
    t i j hi hj hji hmax hmin

/-- A function constant on the upper neighbors of each middle vertex is
constant on the top rank unless factorization applies. -/
theorem top_connected (hD : Skew D) (hγ : (∑ i, γ i) + 2 = D.card) (hnt : ¬ TightSplit D γ)
    (h : ↥(cutRank D γ 2) → ℝ)
    (he : ∀ s : ↥(cutRank D γ 1), ∀ t u : ↥(cutRank D γ 2),
      s.val ⊆ t.val → s.val ⊆ u.val → h t = h u) : ∀ t u, h t = h u := by
  exact connected_unblocked hD hγ (fun W _ he i hp hw ↦ hnt ⟨W, he, i, hp, hw.le⟩) h he

/-- If one more copy of the largest letter fits, we can move the strip to the
highest-priority columns through retained middle vertices. -/
theorem top_connected_of_extra (hD : Skew D) (hγ : (∑ i, γ i) + 2 = D.card)
    (hfit : Fits (height D) (Finsupp.equivFunOnFinite.symm γ + Finsupp.single (Fin.last n) 1))
    (h : ↥(cutRank D γ 2) → ℝ)
    (he : ∀ s : ↥(cutRank D γ 1), ∀ t u : ↥(cutRank D γ 2),
      s.val ⊆ t.val → s.val ⊆ u.val → h t = h u) : ∀ t u, h t = h u := by
  exact connected_unblocked hD hγ (fun _ hm ht _ _ _ ↦ ht.no_extra hm hfit) h he

end FlaggedSkewSchur
