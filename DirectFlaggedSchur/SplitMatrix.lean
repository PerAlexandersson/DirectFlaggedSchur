/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.SplitRepeat
public import DirectFlaggedSchur.MarkedSupport
public import DirectFlaggedSchur.TopConnected
public import DirectFlaggedSchur.ColumnMatrix
import DirectFlaggedSchur.PartialPullback

/-! # Factorization of the entire marked matrix at a tight set of letters -/

public section

namespace FlaggedSkewSchur

open Finset Matrix

variable {m w n : ℕ} {D : Finset (Cell m w)} {γ : Fin n → ℕ} {Z : Finset (Fin n)}
  {q : Factors m w}

@[expose] def tallRequest (Z : Finset (Fin n)) (i : Request D n) (hi : AllowedRequest Z i) :
    Request (tall D Z.card) n :=
  match i with
  | .inl a => .inl a
  | .inr p => .inr (tallCorner Z p hi)

private theorem add_lower (hl : ∀ z ∈ Z, (tallCols D Z.card).card ≤ γ z) (a : Fin n) :
    ∀ z ∈ Z, (tallCols D Z.card).card ≤ (γ + extra a) z :=
  fun z hz ↦ (hl z hz).trans (Nat.le_add_right _ _)

theorem split_allowed (hD : Skew D) (ht : Tight D γ Z) (hq : Admissible D n q)
    (hl : ∀ z ∈ Z, (tallCols D Z.card).card ≤ γ z)
    (i j : Request D n) (hi : AllowedRequest Z i) (hj : AllowedRequest Z j) :
    markedEntry D q γ i j = fillingSum (short D Z.card) q (shortContent D γ Z) *
      markedEntry (tall D Z.card) q (tallContent D γ Z)
        (tallRequest Z i hi) (tallRequest Z j hj) := by
  classical
  rcases i with a | p <;> rcases j with b | r <;> simp only [AllowedRequest] at hi hj
  · have he := fillingSum_split hD ((ht.extra hi).extra hj) (add_lower (add_lower hl a) b)
      Subset.rfl (short_union_tall D Z.card).symm q
    rwa [shortContent_extra _ _ hj, shortContent_extra _ _ hi,
      tallContent_extra _ _ hj, tallContent_extra _ _ hi] at he
  · simp only [tallRequest, markedEntry, tallCorner_val,
      split_erase hD (ht.extra hi) (add_lower hl a) hj q,
      shortContent_extra _ _ hi, tallContent_extra _ _ hi]
    rw [mul_left_comm]
  · simp only [tallRequest, markedEntry, tallCorner_val,
      split_erase hD (ht.extra hj) (add_lower hl b) hi q,
      shortContent_extra _ _ hj, tallContent_extra _ _ hj]
    rw [mul_left_comm]
  · by_cases hp : p = r
    · subst r
      exact split_repeat hD ht hq hl p hi
    have hne : tallCorner Z p hi ≠ tallCorner Z r hj := fun h ↦
      hp (Subtype.ext (by simpa only [tallCorner_val] using congrArg Subtype.val h))
    simp only [tallRequest, markedEntry, ite_eq_right hp, ite_eq_right hne, tallCorner_val]
    split
    · rw [mul_zero]
    · rw [split_erase_two hD ht hl hi hj, mul_left_comm]

open Classical in
/-- Ordinary requests in the tight set and requests in short columns give
zero rows. All other entries use the same scalar short filling count. -/
theorem markedMatrix_split (hD : Skew D) (ht : Tight D γ Z) (hq : Admissible D n q)
    (hl : ∀ z ∈ Z, (tallCols D Z.card).card ≤ γ z) :
    let f (i : Request D n) := if h : AllowedRequest Z i then some (tallRequest Z i h) else none
    ∀ i j, markedMatrix D q γ i j = fillingSum (short D Z.card) q (shortContent D γ Z) *
      ((f i).elim 0 fun a ↦ (f j).elim 0 fun b ↦
        markedMatrix (tall D Z.card) q (tallContent D γ Z) a b) := by
  classical
  intro f i j
  by_cases hi : AllowedRequest Z i
  · by_cases hj : AllowedRequest Z j
    · simp only [f, dite_eq_left hi, dite_eq_left hj, Option.elim_some]
      exact split_allowed hD ht hq hl i j hi hj
    · have he : markedMatrix D q γ i j = 0 := by
        by_contra hn
        exact hj (marked_support ht hq hn).2.2
      simp [f, hi, hj, he]
  · have he : markedMatrix D q γ i j = 0 := by
      by_contra hn
      exact hi (marked_support ht hq hn).2.1
    simp [f, hi, he]

/-- Close the gaps between the tall columns. The resulting diagram has
exactly one column index for each tall column, even if no short column was removed. -/
theorem markedBound_of_tall (hD : Skew D) (hγ : (∑ i, γ i) + 2 = D.card)
    (hq : Admissible D n q) (ht : Tight D γ Z)
    (ih : ∀ B : Finset (Cell m (tallCols D Z.card).card), Skew B →
      B.card = (tall D Z.card).card → ∀ p : Factors m (tallCols D Z.card).card,
      Admissible B n p → (∑ i, tallContent D γ Z i) + 2 = B.card →
      MarkedBound B p (tallContent D γ Z)) : MarkedBound D q γ := by
  classical
  by_cases hz : markedMatrix D q γ = 0
  · intro x y hx
    simp [hz] at hx
  obtain ⟨i, j, hij⟩ : ∃ i j, markedMatrix D q γ i j ≠ 0 := by
    by_contra! h
    exact hz (Matrix.ext h)
  have hl := (marked_support ht hq hij).1
  have hb : MarkedBound (tall D Z.card) q (tallContent D γ Z) := by
    obtain ⟨e, B, hB, he⟩ := compress_columns hD (tallCols D Z.card)
    change B.map (colMap e) = tall D Z.card at he
    have hc : B.card = (tall D Z.card).card := by rw [← he, card_map]
    rw [← he]
    apply MarkedBound.colMap
    refine ih B hB hc _ (col_admissible e ?_) ((ht.tall_degree hγ).trans hc.symm)
    rw [he]
    exact hq.mono (filter_subset _ _)
  let f (i : Request D n) := if h : AllowedRequest Z i then some (tallRequest Z i h) else none
  exact reverse_cauchy_schwarz_of_partial_pullback _ _ f _
    (fillingSum_nonneg (hq.mono (filter_subset _ _)) _) (markedMatrix_split hD ht hq hl) hb

/-- At a tight split, induction on the number of cells suffices. -/
theorem markedBound_of_tight (hD : Skew D) (hγ : (∑ i, γ i) + 2 = D.card)
    (hq : Admissible D n q) (hs : TightSplit D γ)
    (ih : ∀ {u : ℕ} (B : Finset (Cell m u)), Skew B → B.card < D.card →
      ∀ p : Factors m u, Admissible B n p →
        ∀ δ : Fin n → ℕ, (∑ i, δ i) + 2 = B.card → MarkedBound B p δ) :
    MarkedBound D q γ := by
  obtain ⟨Z, ht, hshort⟩ := hs
  apply markedBound_of_tall hD hγ hq (Z := Z) ht
  intro B hB hc p hp hdeg
  exact ih B hB (hc.trans_lt (tall_card_lt _ hshort)) p hp _ hdeg

end FlaggedSkewSchur
