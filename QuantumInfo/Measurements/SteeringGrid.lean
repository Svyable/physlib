/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringMesh

/-!
# Finite bounds for the sharp four-label threshold

Finite searches on cube faces approximate the sharp visibility with a certified error.

## i. Overview

Round the optimal response tetrahedron and use the directional cuts to
control the loss of visibility. Degenerate candidates get score zero.
A positive score always comes with a valid four-label model, and the
width bound gives a matching upper estimate on the unknown optimum.

## ii. Key results

- `Steering.round_cuts` quantifies how rounding affects every test direction.
- `Steering.grid_bracket` bounds the critical visibility by two finite expressions.

## iii. Table of contents

- A. Rounding projected responses
- B. Finite scores
- C. Two-sided bound

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

variable {n : ℕ} {K t : ℝ} {A B C : HermitianMat Qubit ℂ} {M : Matrix (Fin 4) (Fin 4) ℝ}

/-! ## A. Rounding projected responses -/

/-- Assemble four mesh points as homogeneous columns. -/
def gridMatrix {n : ℕ} (u : Fin 4 → FaceCode n) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![fun _ => 1, fun i => (facePoint n (u i)).1,
    fun i => (facePoint n (u i)).2.1, fun i => (facePoint n (u i)).2.2]

lemma grid_cube (hn : 0 < n) (u : Fin 4 → FaceCode n) : ResponseCube (gridMatrix u) :=
  ⟨fun _ => rfl, fun i => (face_bound hn (u i)).1, fun i => (face_bound hn (u i)).2.1,
    fun i => (face_bound hn (u i)).2.2⟩

lemma node_loss {r a b : ℝ} (x : ℝ) (h : |b - r * a| ≤ 1 / (n : ℝ)) :
    x * b - r * (x * a) ≤ |x| * (1 / (n : ℝ)) := by
  rw [show x * b - r * (x * a) = x * (b - r * a) by ring]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg x)

lemma round_cuts (hn : 0 < n) (hw : WidthBound A B C K) (ht : 0 ≤ t)
    (hm : ResponseCube M) (h : PassesCuts A B C t M) :
    ∃ u : Fin 4 → FaceCode n, PassesCuts A B C (t - K / n) (gridMatrix u) := by
  choose u r hr hx hy hz using fun i =>
    face_approx hn (hm.2.1 i) (hm.2.2.1 i) (hm.2.2.2 i)
  refine ⟨u, fun x y z => ?_⟩
  obtain ⟨i, hi⟩ := h x y z
  refine ⟨i, ?_⟩
  have hn' : projection3 M i x y z ≤ 0 :=
    hi.trans (neg_nonpos.mpr (mul_nonneg ht (by unfold radial; positivity)))
  have hr' : r i * projection3 M i x y z ≤ projection3 M i x y z := by
    simpa only [one_mul] using mul_le_mul_of_nonpos_right (hr i) hn'
  have hw' := mul_le_mul_of_nonneg_right (hw x y z) (show (0 : ℝ) ≤ 1 / n by positivity)
  change x * (facePoint n (u i)).1 + y * (facePoint n (u i)).2.1 +
    z * (facePoint n (u i)).2.2 ≤ _
  unfold projection3 at hi hr'
  simp only [div_eq_mul_inv] at hw' ⊢
  have h1 := node_loss x (hx i)
  have h2 := node_loss y (hy i)
  have h3 := node_loss z (hz i)
  simp only [div_eq_mul_inv] at h1 h2 h3
  linarith only [hi, hr', hw', h1, h2, h3]

/-! ## B. Finite scores -/

/-- Capped visibility from four inverse rows. Invalid matrices score zero. -/
def gridScore (A B C : HermitianMat Qubit ℂ) (u : Fin 4 → FaceCode n) : ℝ := by
  classical
  exact if CubeSimplex (gridMatrix u) (gridMatrix u)⁻¹ then
    tetraVisibility (gridMatrix u)⁻¹ A B C else 0

/-- A maximum over a finite type of size `(1 + 6 * (n+1)^2)^4`. -/
def gridBest (n : ℕ) (A B C : HermitianMat Qubit ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun u : Fin 4 → FaceCode n => gridScore A B C u)

lemma grid_nonneg (n : ℕ) (A B C : HermitianMat Qubit ℂ) : 0 ≤ gridBest n A B C := by
  unfold gridBest
  apply Finset.le_sup'_of_le _ (Finset.mem_univ (fun _ : Fin 4 => (none : FaceCode n)))
  unfold gridScore
  split
  · rename_i hs
    exact (tetra_bounds hs A B C).1
  · exact le_rfl

lemma grid_sound (n : ℕ) (ha : A.trace = 0) (hb : B.trace = 0) (hc : C.trace = 0) :
    gridBest n A B C ≤ criticalVisibility 4 A B C := by
  rw [gridBest, Finset.sup'_le_iff]
  intro u _
  unfold gridScore
  split
  · rename_i hs
    have hv := tetra_bounds hs A B C
    exact (label_visibility_iff (by decide : 0 < 4) hv).mp (tetra_model ha hb hc hv hs le_rfl)
  · exact (critical_bounds (by decide : 0 < 4) A B C).1

/-! ## C. Two-sided bound -/

/-- The finite search gives a one-sided error at most `K/n` in the critical visibility. -/
lemma grid_bracket (hn : 0 < n) (hK : 0 ≤ K) (hw : WidthBound A B C K)
    (ha : A.trace = 0) (hb : B.trace = 0) (hc : C.trace = 0) :
    criticalVisibility 4 A B C ∈ Set.Icc (gridBest n A B C) (gridBest n A B C + K / n) := by
  refine ⟨grid_sound n ha hb hc, ?_⟩
  rw [← sub_le_iff_le_add]
  have ht := critical_bounds (by decide : 0 < 4) A B C
  rcases le_or_gt (criticalVisibility 4 A B C - K / n) 0 with hz | hp
  · exact hz.trans (grid_nonneg n A B C)
  have hf := (label_visibility_iff (by decide : 0 < 4) ht).mpr le_rfl
  obtain ⟨M, hm, h⟩ := model_cuts ha hb hc ht.1 hf
  obtain ⟨u, hu⟩ := round_cuts hn hw ht.1 hm h
  have hu' := (sub_le_self (criticalVisibility 4 A B C)
    (show 0 ≤ K / (n : ℝ) by positivity)).trans ht.2
  obtain ⟨hs, hv⟩ := cuts_simplex hw ⟨hp, hu'⟩ (grid_cube hn u) hu
  unfold gridBest
  apply Finset.le_sup'_of_le _ (Finset.mem_univ u)
  rwa [gridScore, ite_eq_left hs]

end Steering
