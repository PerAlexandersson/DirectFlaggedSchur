/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.VertexLabels

/-! # Potentials for a finite weighted graph

For symmetric weights the edge contributions cancel in the sum of the
vertex equations. A zero-sum load therefore forces the extra coordinate to vanish.
-/

public section

namespace FlaggedSkewSchur

open scoped BigOperators

/-- A zero-sum load on a finite connected graph with symmetric nonnegative
weights is the Laplacian of a potential. -/
theorem exists_potential {T : Type} [Fintype T] [Nonempty T]
    (w : T → T → ℝ) (hw : ∀ i j, 0 ≤ w i j) (hs : ∀ i j, w i j = w j i)
    (hc : ∀ h : T → ℝ, (∀ i j, 0 < w i j → h i = h j) → ∀ i j, h i = h j)
    (g : T → ℝ) (hg : ∑ i, g i = 0) :
    ∃ h : T → ℝ, ∀ i, ∑ j, w i j * (h i - h j) = g i := by
  classical
  let Δ (h : T → ℝ) (i : T) := ∑ j, w i j * (h i - h j)
  have hsum (h : T → ℝ) : ∑ i, Δ h i = 0 := by
    have hflip : (∑ i, ∑ j, w i j * h j) = ∑ i, ∑ j, w i j * h i := by
      calc
        _ = ∑ j, ∑ i, w i j * h j := Finset.sum_comm
        _ = _ := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hs j i]
    simp only [Δ, mul_sub, Finset.sum_sub_distrib, hflip, sub_self]
  have hconn (p : T → Prop) (hp : ∀ i j, 0 < w i j → p i → p j) : ∀ i j, p i → p j := by
    have he (i j : T) (h : 0 < w i j) : p i ↔ p j :=
      ⟨hp i j h, hp j i (hs i j ▸ h)⟩
    intro i j hi
    have eq := hc (fun k ↦ if p k then 1 else 0)
      (fun a b h ↦ by simp only [he a b h]) i j
    by_contra hj
    simp [hi, hj] at eq
  let k := Classical.arbitrary T
  obtain ⟨x, z, he⟩ := vertex_labels w hw hconn (fun i ↦ if i = k then 1 else 0)
    (fun i ↦ by split <;> simp) k (by simp) g
  have hz : z = 0 := by
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ ↦ he i)
    simp only [Finset.sum_add_distrib, hg, ← Finset.sum_mul] at h
    simpa [Δ, show (∑ i, ∑ j, w i j * (x i - x j)) = 0 from hsum x] using h
  exact ⟨x, fun i ↦ by simpa [hz] using he i⟩

end FlaggedSkewSchur
