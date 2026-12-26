/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.FiniteTimeEscape
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Guiding centres in a nonuniform transverse magnetic field

## i. Overview

A particle moves in a plane perpendicular to a static magnetic field of variable
strength, without electric forcing. We assume a classical trajectory and use the
signed local gyrofrequency. The centre defined by freezing the field at the
current point has an exact velocity proportional to the material derivative of
the reciprocal frequency. Hence the accumulated error in keeping the centre
fixed can be bounded using just the variation sampled on the orbit.

## ii. Key results

- `Motion.speed_eq` proves conservation of speed even at field zeros.
- `Motion.hasDerivAt_centre` cancels the fast rotation away from zeros.
- `Motion.drift_le` allows a time-dependent accumulated variation budget.
- `Motion.gradient_bound` gives the quadratic dependence on speed.
- `Motion.radius_le` also accounts for the instantaneous gyroradius.

## iii. Table of contents

- A. Lorentz motion
- B. Accumulated drift and radial bounds

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics.
  [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public noncomputable section

namespace Plasma.Cyclotron

open Set
open scoped ComplexConjugate

/-!

## A. Lorentz motion

-/

/-- Planar Lorentz equations with signed angular frequency evaluated at the particle. -/
structure Motion (Ω : ℂ → ℝ) (x v : ℝ → ℂ) : Prop where
  /-- The particle velocity. -/
  position : ∀ t, HasDerivAt x (v t) t
  /-- The perpendicular magnetic acceleration. -/
  velocity : ∀ t, HasDerivAt v (rate (Ω (x t)) * v t) t

variable {Ω κ : ℂ → ℝ} {x v : ℝ → ℂ}

/-- Magnetic forces do no work. -/
lemma Motion.speed_eq (h : Motion Ω x v) (t : ℝ) : ‖v t‖ = ‖v 0‖ := by
  have hz (s : ℝ) : HasDerivAt (fun u => ‖v u‖ ^ 2) 0 s := by
    refine (h.velocity s).norm_sq.congr_deriv ?_
    change 2 * (rate (Ω (x s)) * v s * conj (v s)).re = 0
    simp [rate]
    ring
  have he := is_const_of_deriv_eq_zero (f := fun u => ‖v u‖ ^ 2)
    (fun s => (hz s).differentiableAt) (fun s => (hz s).deriv) t 0
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

/-- Instantaneous centre for reciprocal signed frequency `κ`. -/
def centre (κ : ℂ → ℝ) (x v : ℝ → ℂ) (t : ℝ) : ℂ :=
  x t + rate (κ (x t)) * v t

/-- Directional change of the reciprocal frequency along the particle velocity. -/
def sampled (κ : ℂ → ℝ) (x v : ℝ → ℂ) (t : ℝ) : ℝ :=
  fderiv ℝ κ (x t) (v t)

/-- Only changes in reciprocal frequency contribute to motion of the centre. -/
lemma Motion.hasDerivAt_centre (h : Motion Ω x v) (t : ℝ)
    (hi : κ (x t) * Ω (x t) = 1) (hd : DifferentiableAt ℝ κ (x t)) :
    HasDerivAt (centre κ x v) (rate (sampled κ x v t) * v t) t := by
  have hc : rate (κ (x t)) * rate (Ω (x t)) = -1 := by
    unfold rate
    rw [mul_mul_mul_comm, Complex.I_mul_I, ← Complex.ofReal_mul, hi, Complex.ofReal_one,
      one_mul]
  have hk : HasDerivAt (fun s => κ (x s)) (sampled κ x v t) t :=
    hd.hasFDerivAt.comp_hasDerivAt t (h.position t)
  refine ((h.position t).add ((hk.ofReal_comp.mul_const Complex.I).mul
    (h.velocity t))).congr_deriv ?_
  change v t + (rate (sampled κ x v t) * v t +
    rate (κ (x t)) * (rate (Ω (x t)) * v t)) = _
  rw [← mul_assoc (rate (κ (x t))), hc]
  ring

/-!

## B. Accumulated drift and radial bounds

-/

/-- Accumulate a pointwise rate bound using a differentiable budget. -/
lemma accumulated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {A B : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ s, HasDerivAt f (g s) s) (ha : ∀ s, HasDerivAt A (B s) s)
    (hb : ∀ s ∈ Ico 0 t, ‖g s‖ ≤ B s) : ‖f t - f 0‖ ≤ A t - A 0 := by
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun s => f s - f 0) (f' := g) (B := fun s => A s - A 0) (B' := B)
    (fun s _ => ((hf s).sub_const _).continuousAt.continuousWithinAt)
    (fun s _ => ((hf s).sub_const _).hasDerivWithinAt) (by simp)
    (fun s => (ha s).sub_const _) hb (right_mem_Icc.mpr ht)

variable (hi : ∀ s, κ (x s) * Ω (x s) = 1) (hd : ∀ s, DifferentiableAt ℝ κ (x s))
include hi hd

/-- Accumulated centre displacement is bounded by speed times a variation budget. -/
lemma Motion.drift_le (h : Motion Ω x v) {A B : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ s, HasDerivAt A (B s) s) (hb : ∀ s ∈ Ico 0 t, |sampled κ x v s| ≤ B s) :
    ‖centre κ x v t - centre κ x v 0‖ ≤ (A t - A 0) * ‖v 0‖ := by
  rw [sub_mul]
  refine accumulated ht (fun s => h.hasDerivAt_centre s (hi s) (hd s))
    (fun s => (ha s).mul_const ‖v 0‖) ?_
  intro s hs
  rw [norm_mul, rate, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
    mul_one, h.speed_eq]
  exact mul_le_mul_of_nonneg_right (hb s hs) (norm_nonneg _)

/-- An operator norm bound on the gradient gives a uniform linear drift envelope. -/
lemma Motion.gradient_bound (h : Motion Ω x v) {G t : ℝ} (ht : 0 ≤ t)
    (hg : ∀ s ∈ Ico 0 t, ‖fderiv ℝ κ (x s)‖ ≤ G) :
    ‖centre κ x v t - centre κ x v 0‖ ≤ G * ‖v 0‖ ^ 2 * t := by
  have hb (s : ℝ) (hs : s ∈ Ico 0 t) : |sampled κ x v s| ≤ G * ‖v 0‖ := by
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ κ (x s)).le_opNorm (v s)).trans ?_
    rw [h.speed_eq]
    exact mul_le_mul_of_nonneg_right (hg s hs) (norm_nonneg _)
  refine (h.drift_le hi hd ht (fun s => hasDerivAt_const_mul (x := s) (G * ‖v 0‖))
    hb).trans_eq ?_
  ring

/-- A radial certificate includes both centre drift and the local gyroradius. -/
lemma Motion.radius_le (h : Motion Ω x v) {A B : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ s, HasDerivAt A (B s) s) (hb : ∀ s ∈ Ico 0 t, |sampled κ x v s| ≤ B s) :
    ‖x t‖ ≤ ‖centre κ x v 0‖ + (A t - A 0 + |κ (x t)|) * ‖v 0‖ := by
  have he : x t = centre κ x v 0 + (centre κ x v t - centre κ x v 0) -
      rate (κ (x t)) * v t := by unfold centre; ring
  calc
    _ = ‖centre κ x v 0 + (centre κ x v t - centre κ x v 0) -
        rate (κ (x t)) * v t‖ := congrArg norm he
    _ ≤ _ := norm_sub_le _ _
    _ ≤ ‖centre κ x v 0‖ + (A t - A 0) * ‖v 0‖ + ‖rate (κ (x t)) * v t‖ :=
      add_le_add ((norm_add_le _ _).trans
        (add_le_add le_rfl (h.drift_le hi hd ht ha hb))) le_rfl
    _ = _ := by
      rw [norm_mul, rate, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
        mul_one, h.speed_eq t]
      ring

end Plasma.Cyclotron
