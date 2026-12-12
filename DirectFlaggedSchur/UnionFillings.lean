/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Marked
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-! # Fillings of a disjoint union of cells -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D A B : Finset (Cell m w)}

private def unionCells (h : Disjoint A B) (he : D = A ∪ B) : (A ⊕ B) ≃ D :=
  (Equiv.Finset.union A B h).trans
    (Equiv.cast (congrArg (fun S : Finset (Cell m w) ↦ ↥S) he.symm))

/-- A filling of a disjoint union is a pair of fillings of its two parts. -/
def unionFillingsEquiv (h : Disjoint A B) (he : D = A ∪ B) :
    (D → Fin n) ≃ (A → Fin n) × (B → Fin n) :=
  ((unionCells h he).symm.arrowCongr (Equiv.refl (Fin n))).trans
    (Equiv.sumArrowEquivProdArrow A B (Fin n))

@[simp]
theorem unionFillingsEquiv_apply_fst (h : Disjoint A B) (he : D = A ∪ B)
    (T : D → Fin n) (x : A) :
    (unionFillingsEquiv h he T).1 x =
      T ⟨x.val, he.symm ▸ mem_union.mpr (Or.inl x.property)⟩ := by
  subst D
  rfl

@[simp]
theorem unionFillingsEquiv_apply_snd (h : Disjoint A B) (he : D = A ∪ B)
    (T : D → Fin n) (x : B) :
    (unionFillingsEquiv h he T).2 x =
      T ⟨x.val, he.symm ▸ mem_union.mpr (Or.inr x.property)⟩ := by
  subst D
  rfl

@[simp]
theorem unionFillingsEquiv_symm_apply_left (h : Disjoint A B) (he : D = A ∪ B)
    (F : (A → Fin n) × (B → Fin n)) (x : A) :
    (unionFillingsEquiv h he).symm F ⟨x.val, he.symm ▸ mem_union.mpr (Or.inl x.property)⟩ =
      F.1 x := by
  rw [← unionFillingsEquiv_apply_fst h he ((unionFillingsEquiv h he).symm F) x,
    Equiv.apply_symm_apply]

@[simp]
theorem unionFillingsEquiv_symm_apply_right (h : Disjoint A B) (he : D = A ∪ B)
    (F : (A → Fin n) × (B → Fin n)) (x : B) :
    (unionFillingsEquiv h he).symm F ⟨x.val, he.symm ▸ mem_union.mpr (Or.inr x.property)⟩ =
      F.2 x := by
  rw [← unionFillingsEquiv_apply_snd h he ((unionFillingsEquiv h he).symm F) x,
    Equiv.apply_symm_apply]

private theorem multiplicity_eq_sum_indicator (T : D → Fin n) (i : Fin n) :
    multiplicity T i = ∑ x : D, if T x = i then 1 else 0 := by
  rw [multiplicity, ← sum_filter, card_eq_sum_ones]

/-- Letter multiplicities add under restriction to the two parts. -/
theorem multiplicity_union (h : Disjoint A B) (he : D = A ∪ B) (T : D → Fin n) :
    multiplicity T =
      multiplicity (unionFillingsEquiv h he T).1 + multiplicity (unionFillingsEquiv h he T).2 := by
  funext i
  simp only [Pi.add_apply, multiplicity_eq_sum_indicator]
  rw [← Equiv.sum_comp (unionCells h he), Fintype.sum_sum_type]
  rfl

/-- Filling weights multiply under restriction to the two parts. -/
theorem fillWeight_union (h : Disjoint A B) (he : D = A ∪ B)
    (q : Factors m w) (T : D → Fin n) :
    fillWeight q T =
      fillWeight q (unionFillingsEquiv h he T).1 * fillWeight q (unionFillingsEquiv h he T).2 := by
  subst D
  unfold fillWeight
  rw [← Equiv.prod_comp (unionCells h rfl), Fintype.prod_sum_type]
  rfl

/-- For parts with disjoint columns, only the row inequalities have to be
checked between the two restrictions. -/
theorem semistandard_union_iff (h : Disjoint A B) (he : D = A ∪ B) (T : D → Fin n)
    (hdiff : ∀ x : A, ∀ y : B, x.val.2 ≠ y.val.2) :
    Semistandard T ↔
      Semistandard (unionFillingsEquiv h he T).1 ∧ Semistandard (unionFillingsEquiv h he T).2 ∧
        ∀ x : A, ∀ y : B, x.val.1 = y.val.1 →
          (x.val.2 ≤ y.val.2 →
            (unionFillingsEquiv h he T).1 x ≤ (unionFillingsEquiv h he T).2 y) ∧
          (y.val.2 ≤ x.val.2 →
            (unionFillingsEquiv h he T).2 y ≤ (unionFillingsEquiv h he T).1 x) := by
  subst D
  let l (x : A) : ↥(A ∪ B : Finset (Cell m w)) := ⟨x.val, mem_union.mpr (Or.inl x.property)⟩
  let r (x : B) : ↥(A ∪ B : Finset (Cell m w)) := ⟨x.val, mem_union.mpr (Or.inr x.property)⟩
  constructor
  · intro hT
    refine ⟨fun x y ↦ hT (l x) (l y), fun x y ↦ hT (r x) (r y), ?_⟩
    intro x y he
    exact ⟨(hT (l x) (r y)).1 he, (hT (r y) (l x)).1 he.symm⟩
  · rintro ⟨hl, hr, hcross⟩ x y
    rcases mem_union.mp x.property with hx | hx <;> rcases mem_union.mp y.property with hy | hy
    · exact hl ⟨x.val, hx⟩ ⟨y.val, hy⟩
    · let a : A := ⟨x.val, hx⟩
      let b : B := ⟨y.val, hy⟩
      exact ⟨fun he ↦ (hcross a b he).1, fun hc _ ↦ (hdiff a b hc).elim⟩
    · let a : A := ⟨y.val, hy⟩
      let b : B := ⟨x.val, hx⟩
      exact ⟨fun he ↦ (hcross a b he.symm).2, fun hc _ ↦ (hdiff a b hc.symm).elim⟩
    · exact hr ⟨x.val, hx⟩ ⟨y.val, hy⟩

end FlaggedSkewSchur
