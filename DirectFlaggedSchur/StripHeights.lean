/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.ColumnOrder
public import DirectFlaggedSchur.StripObstruction

/-! # Column heights for the complement of a strip -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D S : Finset (Cell m w)}

/-- The height drops by one exactly in the columns of the removed strip. -/
theorem strip_height (hs : S ⊆ D) (ht : Strip (D \ S)) :
    height S = fun j ↦ height D j - if j ∈ (D \ S).image Prod.snd then 1 else 0 := by
  funext j
  let F := D.filter (fun y ↦ y.2 = j)
  let G := S.filter (fun y ↦ y.2 = j)
  have hGF : G ⊆ F := filter_subset_filter _ hs
  have he : F \ G = (D \ S).filter (fun y ↦ y.2 = j) := by
    ext y
    simp only [F, G, mem_sdiff, mem_filter]
    constructor
    · rintro ⟨⟨hyD, hyj⟩, hny⟩
      exact ⟨⟨hyD, fun hyS ↦ hny ⟨hyS, hyj⟩⟩, hyj⟩
    · rintro ⟨⟨hyD, hny⟩, hyj⟩
      exact ⟨⟨hyD, hyj⟩, fun h ↦ hny h.1⟩
  have hd : height D j - height S j = ((D \ S).filter (fun y ↦ y.2 = j)).card := by
    change F.card - G.card = _
    rw [← card_sdiff_of_subset hGF, he]
  have hc : ((D \ S).filter (fun y ↦ y.2 = j)).card =
      if j ∈ (D \ S).image Prod.snd then 1 else 0 := by
    by_cases hj : j ∈ (D \ S).image Prod.snd
    · obtain ⟨x, hx, hxj⟩ := mem_image.mp hj
      have hEq : (D \ S).filter (fun y ↦ y.2 = j) = {x} := by
        ext y
        rw [mem_filter, mem_singleton]
        exact ⟨fun ⟨hy, hyj⟩ ↦ ht y hy x hx (hyj.trans hxj.symm),
          fun h ↦ h.symm ▸ ⟨hx, hxj⟩⟩
      rw [ite_eq_left hj, hEq, card_singleton]
    · rw [ite_eq_right hj, card_eq_zero]
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact hj (mem_image.mpr ⟨y, (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩)
  change height S j = height D j - (if j ∈ (D \ S).image Prod.snd then 1 else 0)
  rw [← hc, ← hd, Nat.sub_sub_self (height_mono hs j)]

private theorem height_pos_of_cell {x : Cell m w} (hx : x ∈ D) : 0 < height D x.2 :=
  card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩

/-- Moving a cell to a horizontal strip preserves the strip when its column was vacant. -/
theorem strip_erase {x : Cell m w} (hs : S ⊆ D) (ht : Strip (D \ S)) (hx : x ∈ S)
    (hi : x.2 ∉ (D \ S).image Prod.snd) : Strip (D \ S.erase x) := by
  rw [sdiff_erase (hs hx)]
  intro a ha b hb hab
  rcases mem_insert.mp ha with ha' | ha'
  · subst a
    rcases mem_insert.mp hb with hb' | hb'
    · exact hb'.symm
    · exact (hi (mem_image.mpr ⟨b, hb', hab.symm⟩)).elim
  · rcases mem_insert.mp hb with hb' | hb'
    · subst b
      exact (hi (mem_image.mpr ⟨a, ha', hab⟩)).elim
    · exact ht a ha' b hb' hab

/-- If removing a cell of highest priority outside the strip prevents a placement,
there is a tight set containing the last letter and larger than that column's height. -/
theorem strip_erase_fits_or_last_tight (hs : S ⊆ D) (ht : Strip (D \ S)) {x : Cell m w}
    (hx : x ∈ S) (hi : x.2 ∉ (D \ S).image Prod.snd)
    (hmax : ∀ j ∉ (D \ S).image Prod.snd, priority D j ≤ priority D x.2)
    (γ : Fin (n + 1) → ℕ) (hlast : γ (Fin.last n) = (D \ S).card)
    (hfit : Fits (height S) (Finsupp.equivFunOnFinite.symm (γ ∘ Fin.castSucc))) :
    Fits (height (S.erase x)) (Finsupp.equivFunOnFinite.symm (γ ∘ Fin.castSucc)) ∨
      ∃ W : Finset (Fin (n + 1)), Fin.last n ∈ W ∧ height D x.2 < W.card ∧
        (∑ z ∈ W, γ z) = ∑ j, min W.card (height D j) := by
  let α : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (γ ∘ Fin.castSucc)
  by_cases hf : Fits (height (S.erase x)) α
  · exact Or.inl hf
  let T := (D \ S).image Prod.snd
  have hpos : ∀ j ∈ T, 0 < height D j := by
    intro j hj
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hj
    exact height_pos_of_cell (mem_sdiff.mp hy).1
  have hmax' : ∀ j ∉ T, height D j ≤ height D x.2 := by
    intro j hj
    exact le_of_not_gt (fun hlt ↦ (not_lt_of_ge (hmax j hj)) (priority_lt_of_height D hlt))
  have he : D \ S.erase x = insert x (D \ S) := sdiff_erase (hs hx)
  have hstrip := strip_erase hs ht hx hi
  have hheight : height (S.erase x) =
      fun j ↦ height D j - if j ∈ insert x.2 T then 1 else 0 := by
    rw [strip_height ((erase_subset x S).trans hs) hstrip, he, image_insert]
  have hbad : ¬ Fits (fun j ↦ height D j - if j ∈ insert x.2 T then 1 else 0) α :=
    hheight ▸ hf
  have hTc : T.card = (D \ S).card := card_image_of_injOn fun a ha b hb hab ↦ ht a ha b hb hab
  let γF : Fin (n + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm γ
  have hγ (z : Fin (n + 1)) : γF z = γ z := by
    simp only [γF, Finsupp.coe_equivFunOnFinite_symm]
  obtain ⟨W, hmem, hw, heq⟩ := strip_obstruction_tight (height D) T hpos x.2 hi
    (height_pos_of_cell (hs hx)) hmax' α (strip_height hs ht ▸ hfit) hbad γF
    (fun z ↦ by simp only [hγ, α, Finsupp.coe_equivFunOnFinite_symm, Function.comp_apply])
    ((hγ _).trans (hlast.trans hTc.symm))
  exact Or.inr ⟨W, hmem, hw, by simpa only [hγ] using heq⟩

/-- If removing a cell of highest priority outside the strip prevents a placement,
there is a tight set of letters larger than that column's height. -/
theorem strip_erase_fits_or_tight (hs : S ⊆ D) (ht : Strip (D \ S)) {x : Cell m w}
    (hx : x ∈ S) (hi : x.2 ∉ (D \ S).image Prod.snd)
    (hmax : ∀ j ∉ (D \ S).image Prod.snd, priority D j ≤ priority D x.2)
    (γ : Fin (n + 1) → ℕ) (hlast : γ (Fin.last n) = (D \ S).card)
    (hfit : Fits (height S) (Finsupp.equivFunOnFinite.symm (γ ∘ Fin.castSucc))) :
    Fits (height (S.erase x)) (Finsupp.equivFunOnFinite.symm (γ ∘ Fin.castSucc)) ∨
      ∃ W : Finset (Fin (n + 1)), height D x.2 < W.card ∧
        (∑ z ∈ W, γ z) = ∑ j, min W.card (height D j) := by
  refine (strip_erase_fits_or_last_tight hs ht hx hi hmax γ hlast hfit).imp_right ?_
  exact fun ⟨W, _, hw, he⟩ ↦ ⟨W, hw, he⟩

end FlaggedSkewSchur
