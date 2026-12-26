/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!

# Guiding centres in a turning magnetic field

A trajectory estimate for Lorentz motion with a variable gyrofrequency vector.

## i. Overview

Use Cartesian coordinates and write the Lorentz acceleration as `v × Ω + F`,
with electric acceleration `F`. The vector `w` is normally `Ω / |Ω|²` in Euclidean
coordinates. The cancellation only needs `Ω ⋅ w = 1`. The centre `x + v × w`
then travels at the parallel plus electric drift velocity with a residual `v × w'`.
The derivative of `w` includes changes of direction as well as field strength.

We compare with a prescribed Lipschitz velocity field `U` evaluated on an independent
trajectory. The model mismatch on the actual orbit is an explicit input. Bounds
on the size and material derivative of `w` are required. All error estimates use
the maximum coordinate norm.

## ii. Key results

- `ClassicalMechanics.CurvedField.centre_deriv` removes the fast rotation.
- `ClassicalMechanics.CurvedField.orbit_error` bounds the distance to a comparison orbit.

## iii. Table of contents

- A. The rotating field
- B. Trajectory comparison

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition,
  charged particle motion. [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.CurvedField

open Set
open scoped NNReal

local notation "V₃" => Fin 3 → ℝ

/-!

## A. The rotating field

-/

/-- Cartesian cross product for the Lorentz acceleration and centre correction. -/
def cross (v w : V₃) : V₃ :=
  ![v 1 * w 2 - v 2 * w 1, v 2 * w 0 - v 0 * w 2, v 0 * w 1 - v 1 * w 0]

/-- Cartesian scalar product for the parallel velocity projection. -/
def pairing (v w : V₃) : ℝ := v 0 * w 0 + v 1 * w 1 + v 2 * w 2

/-- Parallel transport and electric drift for the reciprocal gyrofrequency vector. -/
def drift (v Ω w F : V₃) : V₃ := pairing v w • Ω + cross F w

/-- The gyromotion cancels against the velocity derivative in the centre correction. -/
lemma cancel (v Ω w F : V₃) (hw : pairing Ω w = 1) :
    v + cross (cross v Ω + F) w = drift v Ω w F := by
  unfold pairing at hw
  funext i
  fin_cases i <;> simp [cross, drift, pairing]
  · linear_combination -v 0 * hw
  · linear_combination -v 1 * hw
  · linear_combination -v 2 * hw

private lemma cross_deriv {v w : ℝ → V₃} {p q : V₃} {t : ℝ}
    (hv : HasDerivAt v p t) (hw : HasDerivAt w q t) :
    HasDerivAt (fun s => cross (v s) (w s)) (cross p (w t) + cross (v t) q) t := by
  have h (i j : Fin 3) := (((hasDerivAt_pi.mp hv) i).mul ((hasDerivAt_pi.mp hw) j)).sub
    (((hasDerivAt_pi.mp hv) j).mul ((hasDerivAt_pi.mp hw) i))
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp [cross]
  · exact (h 1 2).congr_deriv (by ring)
  · exact (h 2 0).congr_deriv (by ring)
  · exact (h 0 1).congr_deriv (by ring)

variable {x v w y : ℝ → V₃}

/-- Exact centre velocity, including the change in direction of the field. -/
lemma centre_deriv {t : ℝ} {Ω F q : V₃} (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v (cross (v t) Ω + F) t) (hw : HasDerivAt w q t)
    (hi : pairing Ω (w t) = 1) :
    HasDerivAt (fun s => x s + cross (v s) (w s))
      (drift (v t) Ω (w t) F + cross (v t) q) t := by
  refine (hx.add (cross_deriv hv hw)).congr_deriv ?_
  rw [← add_assoc, cancel _ _ _ _ hi]

/-!

## B. Trajectory comparison

-/

/-- Componentwise estimate for the radius and the turning residual. -/
lemma cross_le {p q : V₃} {V W : ℝ} (hp : ‖p‖ ≤ V) (hq : ‖q‖ ≤ W) :
    ‖cross p q‖ ≤ 2 * V * W := by
  have hv := (norm_nonneg _).trans hp
  have hw := (norm_nonneg _).trans hq
  have h (i j : Fin 3) : ‖p i * q j‖ ≤ V * W := by
    rw [norm_mul]
    exact mul_le_mul ((norm_le_pi_norm p i).trans hp) ((norm_le_pi_norm q j).trans hq)
      (norm_nonneg _) hv
  have he (i j : Fin 3) : ‖p i * q j - p j * q i‖ ≤ 2 * V * W := by
    rw [mul_assoc, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h i j) (h j i))
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  fin_cases i
  · exact he 1 2
  · exact he 2 0
  · exact he 0 1

/-- Compare the particle to the solution of the drift equation starting at the
particle position. The error terms account for radius, field variation, model
mismatch and evaluating the drift at the shifted centre. -/
lemma orbit_error {a b V W D ε : ℝ} {K : ℝ≥0} (hab : a ≤ b) (Ω F q : ℝ → V₃)
    (U : ℝ → V₃ → V₃) (hU : ∀ t, LipschitzWith K (U t)) (ha : y a = x a)
    (hx : ∀ t ∈ Icc a b, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (cross (v t) (Ω t) + F t) t)
    (hw : ∀ t ∈ Icc a b, HasDerivAt w (q t) t)
    (hi : ∀ t ∈ Icc a b, pairing (Ω t) (w t) = 1)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (U t (y t)) t)
    (hV : ∀ t ∈ Icc a b, ‖v t‖ ≤ V) (hW : ∀ t ∈ Icc a b, ‖w t‖ ≤ W)
    (hD : ∀ t ∈ Icc a b, ‖q t‖ ≤ D)
    (he : ∀ t ∈ Icc a b, dist (drift (v t) (Ω t) (w t) (F t)) (U t (x t)) ≤ ε) :
    dist (x b) (y b) ≤ 2 * V * W +
      gronwallBound (2 * V * W) K (2 * V * D + ε + K * (2 * V * W)) (b - a) := by
  let c (t : ℝ) := x t + cross (v t) (w t)
  let u (t : ℝ) := drift (v t) (Ω t) (w t) (F t)
  let r (t : ℝ) := u t + cross (v t) (q t)
  have hc (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt c (r t) t :=
    centre_deriv (hx t ht) (hv t ht) (hw t ht) (hi t ht)
  have radius (t : ℝ) (ht : t ∈ Icc a b) : dist (c t) (x t) ≤ 2 * V * W := by
    unfold c
    rw [dist_self_add_left]
    exact cross_le (hV t ht) (hW t ht)
  have err (t : ℝ) (h : t ∈ Ico a b) :
      dist (r t) (U t (c t)) ≤ 2 * V * D + ε + K * (2 * V * W) := by
    have ht := Ico_subset_Icc_self h
    refine (dist_triangle4 _ (u t) (U t (x t)) _).trans (add_le_add (add_le_add ?_ (he t ht)) ?_)
    · unfold r
      rw [dist_self_add_left]
      exact cross_le (hV t ht) (hD t ht)
    · apply (hU t).dist_le_mul _ _ |>.trans
      rw [dist_comm]
      exact mul_le_mul_of_nonneg_left (radius t ht) K.coe_nonneg
  have hinit : dist (c a) (y a) ≤ 2 * V * W := by
    rw [ha]
    exact radius a (left_mem_Icc.mpr hab)
  have h := dist_le_of_approx_trajectories_ODE (f := c) (f' := r) (g := y)
    (g' := fun t => U t (y t)) (εg := 0) hU
    (fun t ht => (hc t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hc t (Ico_subset_Icc_self ht)).hasDerivWithinAt) err
    (fun t ht => (hy t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hy t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun _ _ => le_of_eq (dist_self _)) hinit b (right_mem_Icc.mpr hab)
  rw [add_zero] at h
  exact (dist_triangle _ (c b) _).trans
    (add_le_add (by rw [dist_comm]; exact radius b (right_mem_Icc.mpr hab)) h)

end ClassicalMechanics.CurvedField
