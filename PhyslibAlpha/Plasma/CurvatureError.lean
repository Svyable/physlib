/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.CurvatureDrift
public import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!

# Error estimates for curvature transport

Two trajectory estimates with explicit transverse velocity dependence.

## i. Overview

The turning residual of the instantaneous centre contains at least one factor
of transverse velocity. Bound it using the operator norm of the spatial derivative
of the reciprocal gyrofrequency vector. All vector norms are coordinate maxima.

For a comparison velocity sampled on the Lorentz orbit the accumulated cost uses
an arbitrary differentiable budget. For an independent trajectory we use a
Lipschitz condition and keep separate costs for the model mismatch, evaluating
at the shifted centre, and returning to the particle.

## ii. Key results

- `residual_le` controls the terms left after extracting curvature.
- `Motion.accumulated_error` allows a time-dependent rate bound.
- `Motion.orbit_error` controls the distance to a separate solution.

## iii. Table of contents

- A. Local bounds
- B. Accumulated error and trajectory comparison

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics.
  [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public noncomputable section

namespace Plasma.Gyro

open Matrix Set
open scoped NNReal

/-!

## A. Local bounds

-/

private lemma cross_bound (p q : Vec) : ‖p ⨯₃ q‖ ≤ 2 * ‖p‖ * ‖q‖ := by
  have hp (i j : Fin 3) : ‖p i * q j‖ ≤ ‖p‖ * ‖q‖ := by
    rw [norm_mul]
    exact mul_le_mul (norm_le_pi_norm p i) (norm_le_pi_norm q j) (norm_nonneg _) (norm_nonneg _)
  have he (i j : Fin 3) : ‖p i * q j - p j * q i‖ ≤ 2 * ‖p‖ * ‖q‖ := by
    rw [mul_assoc, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hp i j) (hp j i))
  apply (pi_norm_le_iff_of_nonneg
    (mul_nonneg (mul_nonneg zero_le_two (norm_nonneg p)) (norm_nonneg q))).mpr
  intro i
  fin_cases i
  · exact he 1 2
  · exact he 2 0
  · exact he 0 1

/-- Upper bound for instantaneous displacement from the centre. -/
def radius (b : Vec → Vec) (k : Vec → ℝ) (z u : Vec) : ℝ :=
  2 * ‖u - along (b z) u‖ * ‖weight b k z‖

/-- Pointwise cost of the omitted transverse terms. -/
def turnCost (b : Vec → Vec) (k : Vec → ℝ) (z u : Vec) : ℝ :=
  2 * ‖u - along (b z) u‖ * ‖fderiv ℝ (weight b k) z‖ * (‖u‖ + ‖along (b z) u‖)

lemma centre_distance (b : Vec → Vec) (k : Vec → ℝ) (x v : ℝ → Vec) (t : ℝ) :
    dist (centre b k x v t) (x t) ≤ radius b k (x t) (v t) := by
  rw [centre, dist_self_add_left]
  have he : along (b (x t)) (v t) ⨯₃ weight b k (x t) = 0 := by
    rw [along, weight, map_smul, map_smul, LinearMap.smul_apply, cross_self,
      smul_zero, smul_zero]
  simpa only [map_sub, LinearMap.sub_apply, he, sub_zero, radius] using
    cross_bound (v t - along (b (x t)) (v t)) (weight b k (x t))

/-- A bound that vanishes for instantaneous field-aligned velocity. -/
lemma residual_le (b : Vec → Vec) (k : Vec → ℝ) (z u : Vec) :
    ‖residual b k z u‖ ≤ turnCost b k z u := by
  let a := along (b z) u
  let D := fderiv ℝ (weight b k) z
  have he (p q : Vec) : ‖p ⨯₃ D q‖ ≤ 2 * ‖p‖ * (‖D‖ * ‖q‖) :=
    (cross_bound _ _).trans (mul_le_mul_of_nonneg_left (D.le_opNorm q)
      (mul_nonneg zero_le_two (norm_nonneg _)))
  refine ((norm_add_le _ _).trans (add_le_add (he (u - a) u) (he a (u - a)))).trans_eq ?_
  unfold turnCost a D
  ring

/-!

## B. Accumulated error and trajectory comparison

-/

variable {b : Vec → Vec} {k : Vec → ℝ} {x v y : ℝ → Vec}

/-- No growth factor is needed for the integral of the sampled transport velocity. -/
lemma Motion.accumulated_error (h : Motion b k x v) {A B : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hy : ∀ s, HasDerivAt y (transport b k (x s) (v s)) s)
    (ha : ∀ s, HasDerivAt A (B s) s)
    (hb : ∀ s ∈ Ico 0 t, turnCost b k (x s) (v s) ≤ B s) :
    ‖centre b k x v t - y t - (centre b k x v 0 - y 0)‖ ≤ A t - A 0 := by
  have hd (s : ℝ) : HasDerivAt (fun r => centre b k x v r - y r)
      (residual b k (x s) (v s)) s := by
    refine ((h.centre_deriv s).sub (hy s)).congr_deriv ?_
    rw [add_sub_cancel_left]
  exact Cyclotron.accumulated ht hd ha (fun s hs => (residual_le _ _ _ _).trans (hb s hs))

/-- Compare with an independent reduced velocity field. The initial discrepancy
is measured from the instantaneous centre, allowing centre-matched initialization. -/
lemma Motion.orbit_error (h : Motion b k x v) {t δ ε : ℝ} {K : ℝ≥0} (ht : 0 ≤ t)
    {U : ℝ → Vec → Vec} (hU : ∀ s, LipschitzWith K (U s))
    (hy : ∀ s ∈ Icc 0 t, HasDerivAt y (U s (y s)) s)
    (hi : dist (centre b k x v 0) (y 0) ≤ δ)
    (he : ∀ s ∈ Ico 0 t, turnCost b k (x s) (v s) +
      dist (transport b k (x s) (v s)) (U s (x s)) + K * radius b k (x s) (v s) ≤ ε) :
    dist (x t) (y t) ≤ radius b k (x t) (v t) + gronwallBound δ K ε t := by
  let c := centre b k x v
  let d (s : ℝ) := transport b k (x s) (v s)
  let w (s : ℝ) := d s + residual b k (x s) (v s)
  have hw (s : ℝ) : HasDerivAt c (w s) s := h.centre_deriv s
  have herr (s : ℝ) (hs : s ∈ Ico 0 t) : dist (w s) (U s (c s)) ≤ ε := by
    refine (dist_triangle4 _ (d s) (U s (x s)) _).trans
      ((add_le_add (add_le_add ?_ le_rfl) ?_).trans (he s hs))
    · rw [show w s = d s + residual b k (x s) (v s) from rfl, dist_self_add_left]
      exact residual_le _ _ _ _
    · refine ((hU s).dist_le_mul _ _).trans ?_
      rw [dist_comm]
      exact mul_le_mul_of_nonneg_left (centre_distance b k x v s) K.coe_nonneg
  have hg := dist_le_of_approx_trajectories_ODE (f := c) (f' := w) (g := y)
    (g' := fun s => U s (y s)) (εg := 0) hU
    (fun s _ => (hw s).continuousAt.continuousWithinAt)
    (fun s _ => (hw s).hasDerivWithinAt) herr
    (fun s hs => (hy s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hy s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun _ _ => le_of_eq (dist_self _)) hi t (right_mem_Icc.mpr ht)
  rw [add_zero, sub_zero] at hg
  exact (dist_triangle _ (c t) _).trans
    (add_le_add (by rw [dist_comm]; exact centre_distance b k x v t) hg)

end Plasma.Gyro
