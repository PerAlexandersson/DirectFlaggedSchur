/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.SideRequests
import DirectFlaggedSchur.ReservationEntry

/-! # Cut entries with both requests on the left -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D S : Finset (Cell m w)}

private theorem earlier_of_left {a : Fin (n + 1)}
    (h : leftRequest (.inl a : Request D (n + 1)) = 1) : a ≠ Fin.last n := by
  intro he
  simp [leftRequest, he] at h

private theorem inner_of_left {p : Corner D}
    (h : leftRequest (.inr p : Request D (n + 1)) = 1) : p.val.1 = true := by
  cases he : p.val.1 <;> simp [leftRequest, he] at h ⊢

private theorem addRequest_last_of_left (γ : Fin (n + 1) → ℕ) (i : Request D (n + 1))
    (hi : leftRequest i = 1) : addRequest γ i (Fin.last n) = γ (Fin.last n) := by
  cases i with
  | inl a => simp [addRequest, extra, Ne.symm (earlier_of_left hi)]
  | inr => rfl

private theorem outer_mark_empty_of_left (i : Request D (n + 1))
    (hi : leftRequest i = 1) (y : Option (Cell m w)) : markSet i y false = ∅ := by
  cases i with
  | inl => rfl
  | inr p => simp [markSet, inner_of_left hi]

private def restrictCorner (hSD : S ⊆ D) (p : Corner D) (hp : p.val.2 ∈ S) : Corner S :=
  ⟨p.val, hp, fun z hz ↦ p.property.2 z (hSD hz)⟩

private theorem onLeft_mark (hSD : S ⊆ D) (p : Corner D) (hp : p.val.1 = true)
    (hps : p.val.2 ∈ S) :
    onLeft S (.inr p : Request D (n + 1)) = some (.inr (restrictCorner hSD p hps)) := by
  have he : Extreme S true p.val.2 := hp ▸ (restrictCorner hSD p hps).property
  simp [onLeft, hp, cornerOn, he, restrictCorner]

private theorem onLeft_mark_none (p : Corner D) (hp : p.val.1 = true) (hps : p.val.2 ∉ S) :
    onLeft S (.inr p : Request D (n + 1)) = none := by
  have hn : ¬ Extreme S p.val.1 p.val.2 := fun h ↦ hps h.1
  have hn' : ¬ Extreme S true p.val.2 := hp ▸ hn
  simp [onLeft, hp, cornerOn, hn']

private theorem extreme_inner_prefix (hs : Prefix D S) {y : Cell m w} (hy : y ∈ S) :
    Extreme S true y ↔ Extreme D true y := by
  refine ⟨fun h ↦ ⟨hs.1 hy, ?_⟩, fun h ↦ ⟨hy, fun z hz ↦ h.2 z (hs.1 hz)⟩⟩
  intro z hz hzy
  exact h.2 z (hs.2 z hz y hy hzy) hzy

private theorem newlyExposed_restrict_inner (hs : Prefix D S) (p : Corner D)
    (hp : p.val.1 = true) (hps : p.val.2 ∈ S) :
    newlyExposed (restrictCorner hs.1 p hps) =
      (newlyExposed p).filter (· ∈ S) := by
  classical
  have hs' : Prefix (D.erase p.val.2) (S.erase p.val.2) := by
    refine ⟨erase_subset_erase p.val.2 hs.1, ?_⟩
    intro x hx y hy hxy
    exact mem_erase.mpr ⟨(mem_erase.mp hx).1,
      hs.2 x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy⟩
  ext y
  change (y ∈ (S.erase p.val.2).filter
    (fun z ↦ Extreme (S.erase p.val.2) p.val.1 z ∧ ¬ Extreme S p.val.1 z)) ↔
      y ∈ ((D.erase p.val.2).filter (fun z ↦
        Extreme (D.erase p.val.2) p.val.1 z ∧ ¬ Extreme D p.val.1 z)).filter (· ∈ S)
  simp only [mem_filter, hp]
  constructor
  · rintro ⟨hy, hE, hN⟩
    have hyS := mem_of_mem_erase hy
    exact ⟨⟨hs'.1 hy, (extreme_inner_prefix hs' hy).mp hE,
      fun h ↦ hN ((extreme_inner_prefix hs hyS).mpr h)⟩, hyS⟩
  · rintro ⟨⟨hyD, hE, hN⟩, hyS⟩
    have hy := mem_erase.mpr ⟨(mem_erase.mp hyD).1, hyS⟩
    exact ⟨hy, (extreme_inner_prefix hs' hy).mpr hE,
      fun h ↦ hN ((extreme_inner_prefix hs hyS).mp h)⟩

private theorem twice_some (q : Factors m w) (δ : Fin n → ℕ) (i j : Request S n) :
    twice S q δ (some i) (some j) =
      ∑ y ∈ choices i j, reservedSum (booked i j y true) (S \ booked i j y false) q
        (addRequest (addRequest δ i) j) :=
  markedEntry_eq_reserved S q δ i j

private theorem pair_subset_iff (x y : Cell m w) :
    ({x, y} : Finset (Cell m w)) ⊆ S ↔ x ∈ S ∧ y ∈ S := by
  rw [insert_subset_iff, singleton_subset_iff]

private theorem left_reserved (hs : Prefix D S) (q : Factors m w) (γ : Fin (n + 1) → ℕ)
    (i j : Request D (n + 1)) (hi : leftRequest i = 1) (hj : leftRequest j = 1) :
    (∑ y ∈ choices i j, if booked i j y true ⊆ S then
      reservedSum (booked i j y true) S q (addRequest (addRequest γ i) j ∘ Fin.castSucc)
      else 0) = twice S q (γ ∘ Fin.castSucc) (onLeft S i) (onLeft S j) := by
  classical
  rcases i with a | p <;> rcases j with b | r
  · obtain ⟨a, rfl⟩ := Fin.eq_castSucc_of_ne_last (earlier_of_left hi)
    obtain ⟨b, rfl⟩ := Fin.eq_castSucc_of_ne_last (earlier_of_left hj)
    have he : (γ + extra a.castSucc + extra b.castSucc) ∘ Fin.castSucc =
        γ ∘ Fin.castSucc + extra a + extra b := by
      funext c
      simp [extra]
    simpa [onLeft, twice_some, choices, booked, markSet, addRequest] using
      congrArg (reservedSum ∅ S q) he
  · obtain ⟨a, rfl⟩ := Fin.eq_castSucc_of_ne_last (earlier_of_left hi)
    have hr := inner_of_left hj
    by_cases hrs : r.val.2 ∈ S
    · rw [onLeft_mark hs.1 r hr hrs]
      have he : (γ + extra a.castSucc) ∘ Fin.castSucc = γ ∘ Fin.castSucc + extra a := by
        funext c
        simp [extra]
      simpa [onLeft, twice_some, choices, booked, markSet, addRequest,
        hr, hrs, restrictCorner, singleton_subset_iff] using
        congrArg (reservedSum {r.val.2} S q) he
    · rw [onLeft_mark_none r hr hrs]
      simp [onLeft, twice, choices, booked, markSet, hr, hrs, singleton_subset_iff]
  · obtain ⟨b, rfl⟩ := Fin.eq_castSucc_of_ne_last (earlier_of_left hj)
    have hp := inner_of_left hi
    by_cases hps : p.val.2 ∈ S
    · rw [onLeft_mark hs.1 p hp hps]
      have he : (γ + extra b.castSucc) ∘ Fin.castSucc = γ ∘ Fin.castSucc + extra b := by
        funext c
        simp [extra]
      simpa [onLeft, twice_some, choices, booked, markSet, addRequest,
        hp, hps, restrictCorner, singleton_subset_iff] using
        congrArg (reservedSum {p.val.2} S q) he
    · rw [onLeft_mark_none p hp hps]
      simp [twice, choices, booked, markSet, hp, hps, singleton_subset_iff]
  · have hp := inner_of_left hi
    have hr := inner_of_left hj
    by_cases hpr : p = r
    · subst r
      simp only [choices, ite_true, addRequest]
      rw [sum_image (Option.some_injective (Cell m w)).injOn]
      by_cases hps : p.val.2 ∈ S
      · rw [onLeft_mark hs.1 p hp hps, twice_some]
        simp only [choices, ite_true, addRequest]
        rw [sum_image (Option.some_injective (Cell m w)).injOn, newlyExposed_restrict_inner hs p hp]
        rw [Finset.sum_filter]
        simp [booked, markSet, hp, hps, restrictCorner, pair_subset_iff]
      · rw [onLeft_mark_none p hp hps]
        simp [twice, booked, markSet, hp, hps, pair_subset_iff]
    · have hcell : p.val.2 ≠ r.val.2 :=
        fun h ↦ hpr (Subtype.ext (Prod.ext (hp.trans hr.symm) h))
      simp only [choices, ite_eq_right hpr, ite_eq_right hcell, sum_singleton, addRequest]
      by_cases hps : p.val.2 ∈ S
      · by_cases hrs : r.val.2 ∈ S
        · rw [onLeft_mark hs.1 p hp hps, onLeft_mark hs.1 r hr hrs, twice_some]
          have hpr' : restrictCorner hs.1 p hps ≠ restrictCorner hs.1 r hrs :=
            fun h ↦ hcell (congrArg (fun c : Corner S ↦ c.val.2) h)
          have hcell' : (restrictCorner hs.1 p hps).val.2 ≠ (restrictCorner hs.1 r hrs).val.2 :=
            hcell
          simp only [choices, ite_eq_right hpr', ite_eq_right hcell', sum_singleton]
          simp [booked, markSet, addRequest, restrictCorner, hp, hr, hps, hrs, pair_subset_iff]
        · rw [onLeft_mark hs.1 p hp hps, onLeft_mark_none r hr hrs]
          simp [twice, booked, markSet, hp, hr, hrs, pair_subset_iff]
      · rw [onLeft_mark_none p hp hps]
        simp [twice, booked, markSet, hp, hr, hps, pair_subset_iff]

/-- At rank two both requests are on the left and the right strip contributes
exactly one filling. -/
theorem cutEntry_left {γ : Fin (n + 1) → ℕ} (hγ : (∑ i, γ i) + 2 = D.card)
    (q : Factors m w) (t : ↥(cutRank D γ 2)) (i j : Request D (n + 1))
    (hi : leftRequest i = 1) (hj : leftRequest j = 1) :
    cutEntry q γ i j t.val =
      cutFactor n q t.val * twice t.val q (γ ∘ Fin.castSucc)
        (onLeft t.val i) (onLeft t.val j) := by
  classical
  have hs := (mem_cutRank.mp t.property).1.1
  obtain ⟨hstrip, hcard⟩ := top_strip hγ t
  have hb (y : Option (Cell m w)) : booked i j y false = ∅ := by
    rw [booked, outer_mark_empty_of_left i hi none, outer_mark_empty_of_left j hj y, empty_union]
  have hlast : addRequest (addRequest γ i) j (Fin.last n) = γ (Fin.last n) :=
    (addRequest_last_of_left _ j hj).trans (addRequest_last_of_left γ i hi)
  rw [← left_reserved hs q γ i j hi hj, cutEntry, mul_sum]
  apply sum_congr rfl
  intro y _
  dsimp only
  rw [hb, sdiff_empty, hlast]
  by_cases ha : booked i j y true ⊆ t.val <;> simp [hs, hs.1, ha, hstrip, hcard]

end FlaggedSkewSchur
