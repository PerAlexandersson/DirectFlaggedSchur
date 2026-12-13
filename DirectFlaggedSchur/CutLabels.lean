/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.VertexLabels
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Vertex equations on all three ranks of an alphabet cut -/

public section

namespace FlaggedSkewSchur

open Finset Sum

variable {S M T : Type}

/-- A predicate constant along the edges of the cut is constant on the three ranks. -/
@[expose] def CutConnected (B : S → M → ℝ) (E : M → T → ℝ) : Prop :=
  ∀ p : M ⊕ S ⊕ T → Prop,
    (∀ s i, 0 < B s i → (p (inr (inl s)) ↔ p (inl i))) →
    (∀ i t, 0 < E i t → (p (inl i) ↔ p (inr (inr t)))) →
    ∀ u v, p u → p v

variable [Fintype S] [Fintype M] [Fintype T]

omit [Fintype S] in
/-- The strip argument gives connectivity of the upper two ranks.
Each bottom vertex has a middle neighbor. -/
theorem cutConnected_of_top [Nonempty T] (B : S → M → ℝ) (E : M → T → ℝ)
    (r : T → ℝ) (R : M → ℝ) (hB : ∀ s i, 0 ≤ B s i) (hE : ∀ i t, 0 ≤ E i t)
    (hR : ∀ i, ∑ t, E i t * r t = R i) (hRp : ∀ i, 0 < R i)
    (hdown : ∀ s, 0 < ∑ i, B s i * R i)
    (hc : ∀ h : T → ℝ,
      (∀ i j k, 0 < E i j → 0 < E i k → h j = h k) → ∀ j k, h j = h k) :
    CutConnected B E := by
  classical
  intro p h₁ h₂
  let t₀ := Classical.arbitrary T
  have ht (t : T) : p (inr (inr t)) ↔ p (inr (inr t₀)) := by
    have hh := hc (fun j ↦ if p (inr (inr j)) then 1 else 0)
      (fun i j k hj hk ↦ by simp only [← h₂ i j hj, ← h₂ i k hk]) t t₀
    by_cases a : p (inr (inr t)) <;> by_cases b : p (inr (inr t₀)) <;> simp [a, b] at hh ⊢
  have hm (i : M) : p (inl i) ↔ p (inr (inr t₀)) := by
    have hex : ∃ t, 0 < E i t := by
      by_contra! h
      have hz (t : T) := le_antisymm (h t) (hE i t)
      have := hRp i
      rw [← hR i] at this
      simp [hz] at this
    obtain ⟨t, h⟩ := hex
    exact (h₂ i t h).trans (ht t)
  have he (v : M ⊕ S ⊕ T) : p v ↔ p (inr (inr t₀)) := by
    rcases v with i | s | t
    · exact hm i
    · have hex : ∃ i, 0 < B s i := by
        by_contra! h
        have hz (i : M) := le_antisymm (h i) (hB s i)
        have := hdown s
        simp [hz] at this
      obtain ⟨i, h⟩ := hex
      exact (h₁ s i h).trans (hm i)
    · exact ht t
  exact fun u v hu ↦ (he v).mpr ((he u).mp hu)

/-- At each endpoint the local linear term vanishes. At a middle vertex
the two factors have slopes L and R, so their product has zero linear term. -/
theorem cut_labels [Nonempty M] (B : S → M → ℝ) (E : M → T → ℝ)
    (l : S → ℝ) (r : T → ℝ) (L R : M → ℝ)
    (hB : ∀ s i, 0 ≤ B s i) (hE : ∀ i t, 0 ≤ E i t)
    (hl : ∀ s, 0 < l s) (hr : ∀ t, 0 < r t)
    (hLp : ∀ i, 0 < L i) (hRp : ∀ i, 0 < R i)
    (hc : CutConnected B E) (f g : M → ℝ) :
    ∃ (x : M → ℝ) (y : T → ℝ) (v : S → ℝ) (z : ℝ),
      (∀ t, ∑ i, E i t * (f i + L i * (y t - x i)) = 0) ∧
      (∀ s, ∑ i, B s i * (g i + R i * (v s - x i)) = 0) ∧
      ∀ i, R i * (f i + L i * z - ∑ s, B s i * l s * (v s - x i)) +
        L i * (g i + R i * z - ∑ t, E i t * r t * (y t - x i)) = 0 := by
  let w : M ⊕ S ⊕ T → M ⊕ S ⊕ T → ℝ
    | inl i, inr (inl s) => R i * (B s i * l s)
    | inl i, inr (inr t) => L i * (E i t * r t)
    | inr (inl s), inl i => B s i * R i
    | inr (inr t), inl i => E i t * L i
    | _, _ => 0
  let d : M ⊕ S ⊕ T → ℝ := Sum.elim (fun i ↦ 2 * L i * R i) (fun _ ↦ 0)
  let F : M ⊕ S ⊕ T → ℝ := Sum.elim (fun i ↦ -(R i * f i + L i * g i))
    (Sum.elim (fun s ↦ -∑ i, B s i * g i) (fun t ↦ -∑ i, E i t * f i))
  have hw (u v) : 0 ≤ w u v := by
    rcases u with i | s | t <;> rcases v with j | a | b <;> simp only [w] <;> try exact le_rfl
    · exact mul_nonneg (hRp i).le (mul_nonneg (hB a i) (hl a).le)
    · exact mul_nonneg (hLp i).le (mul_nonneg (hE i b) (hr b).le)
    · exact mul_nonneg (hB s j) (hRp j).le
    · exact mul_nonneg (hE j t) (hLp j).le
  have hd (u) : 0 ≤ d u := by
    rcases u with i | v
    · exact (mul_pos (mul_pos zero_lt_two (hLp i)) (hRp i)).le
    · exact le_rfl
  have hconn (p : M ⊕ S ⊕ T → Prop) (hp : ∀ i j, 0 < w i j → p i → p j) : ∀ i j, p i → p j := by
    apply hc p
    · intro s i h
      exact ⟨hp _ _ (mul_pos h (hRp i)), hp _ _ (mul_pos (hRp i) (mul_pos h (hl s)))⟩
    · intro i t h
      exact ⟨hp _ _ (mul_pos (hLp i) (mul_pos h (hr t))), hp _ _ (mul_pos h (hLp i))⟩
  let k := Classical.arbitrary M
  obtain ⟨φ, z, eq⟩ := vertex_labels w hw hconn d hd (inl k)
    (mul_pos (mul_pos zero_lt_two (hLp k)) (hRp k)) F
  refine ⟨fun i ↦ φ (inl i), fun t ↦ φ (inr (inr t)), fun s ↦ φ (inr (inl s)), z,
    fun t ↦ ?_, fun s ↦ ?_, fun i ↦ ?_⟩
  · have h := eq (inr (inr t))
    simp [F, d, w, Fintype.sum_sum_type] at h
    simp only [mul_add, sum_add_distrib, ← mul_assoc, h, add_neg_cancel]
  · have h := eq (inr (inl s))
    simp [F, d, w, Fintype.sum_sum_type] at h
    simp only [mul_add, sum_add_distrib, ← mul_assoc, h, add_neg_cancel]
  · have h := eq (inl i)
    simp [F, d, w, Fintype.sum_sum_type, mul_assoc, ← mul_sum] at h
    simp only [← neg_sub (φ (inl i)), mul_neg, sum_neg_distrib, mul_assoc]
    linarith only [h]

private theorem sum_endpoint_equations (E : M → T → ℝ) (r : T → ℝ) (L R f : M → ℝ)
    (a : M → T → ℝ) (hR : ∀ i, ∑ t, E i t * r t = R i)
    (h : ∀ t, ∑ i, E i t * (f i + L i * a i t) = 0) :
    ∑ i, (R i * f i + L i * ∑ t, E i t * r t * a i t) = 0 := by
  calc
    _ = ∑ i, ∑ t, r t * (E i t * (f i + L i * a i t)) := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← hR i, sum_mul, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun t _ ↦ by ring
    _ = 0 := by rw [sum_comm]; simp only [← mul_sum, h, mul_zero, sum_const_zero]

/-- Every solution of the vertex equations gives the minimizing coordinate.
Summing the equations cancels the contributions of the two ends of each edge. -/
theorem cut_balance {B : S → M → ℝ} {E : M → T → ℝ} {l : S → ℝ} {r : T → ℝ}
    {L R f g : M → ℝ} {a : M → T → ℝ} {b : S → M → ℝ} {z : ℝ}
    (hL : ∀ i, ∑ s, B s i * l s = L i) (hR : ∀ i, ∑ t, E i t * r t = R i)
    (ht : ∀ t, ∑ i, E i t * (f i + L i * a i t) = 0)
    (hs : ∀ s, ∑ i, B s i * (g i + R i * b s i) = 0)
    (hn : ∀ i, R i * (f i + L i * z - ∑ s, B s i * l s * b s i) +
      L i * (g i + R i * z - ∑ t, E i t * r t * a i t) = 0) :
    (∑ i, (R i * f i + L i * g i)) + z * (∑ i, L i * R i) = 0 := by
  have top := sum_endpoint_equations E r L R f a hR ht
  have bot := sum_endpoint_equations (fun i s ↦ B s i) l R L g (fun i s ↦ b s i) hL hs
  have mid := sum_eq_zero (s := univ) (fun i _ ↦ hn i)
  have total := congrArg₂ (· + ·) (congrArg₂ (· + ·) top bot) mid
  simp only [← sum_add_distrib, add_zero] at total
  refine (mul_eq_zero.mp ?_).resolve_left (two_ne_zero (α := ℝ))
  conv_lhs => rhs; rw [mul_sum, ← sum_add_distrib]
  rw [mul_sum]
  refine Eq.trans ?_ total
  exact sum_congr rfl fun i _ ↦ by ring

end FlaggedSkewSchur
