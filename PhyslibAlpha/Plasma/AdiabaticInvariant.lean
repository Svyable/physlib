/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.MomentCorrector
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-!

# A quantitative first adiabatic invariant

Spatial variation at scale ε gives an exact second-order rate for the corrected action.

## i. Overview

Take a fixed field profile and sample it at the slow coordinate `ε • x`. In
the Lorentz equations the velocity is still fast. The signed action has a rate
of order ε. Subtract ε times the explicit rotation primitive. The fast velocity
derivative cancels, leaving only the spatial derivative of the primitive, with
an exact factor of ε squared.

The field hypotheses are local to the sampled orbit. Differentiability of the
correction is needed jointly in space and velocity.

## ii. Key results

- `Motion.slow_rate` extracts the first power of the spatial scale.
- `Motion.adiabatic_deriv` isolates the remaining second-order term.

## iii. Table of contents

- A. Slow spatial profile
- B. Cancellation along the full orbit

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics.
  [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public noncomputable section

namespace Plasma.Gyro

open Matrix

/-!

## A. Slow spatial profile

-/

/-- The spatial scale enters the coefficients through this map alone. -/
def dilation (ε : ℝ) : Vec →L[ℝ] Vec := ε • ContinuousLinearMap.id ℝ Vec

/-- First-order corrected action, evaluated in slow spatial coordinates. -/
def action (b : Vec → Vec) (k : Vec → ℝ) (ε : ℝ) (z w : Vec) : ℝ :=
  moment b k z w - ε * correction b k z w

/-- Spatial rate of the primitive with velocity held fixed. -/
def leakage (b : Vec → Vec) (k : Vec → ℝ) (z w : Vec) : ℝ :=
  fderiv ℝ (Function.uncurry (correction b k)) (z, w) (w, 0)

/-- Differential field assumptions at a single phase point. -/
structure RegularAt (b : Vec → Vec) (k : Vec → ℝ) (z w : Vec) : Prop where
  /-- The direction has a spatial derivative. -/
  dir : DifferentiableAt ℝ b z
  /-- The signed reciprocal frequency has a spatial derivative. -/
  freq : DifferentiableAt ℝ k z
  /-- Differential of the unit-length condition. -/
  tangent : ∀ u, b z ⬝ᵥ fderiv ℝ b z u = 0
  /-- Product rule form of zero divergence of the gyrofrequency vector. -/
  solenoidal : fderiv ℝ k z (b z) = k z * jacTrace (fderiv ℝ b z)
  /-- The explicit first correction admits a phase-space derivative. -/
  smooth : DifferentiableAt ℝ (Function.uncurry (correction b k)) (z, w)

variable {b : Vec → Vec} {k : Vec → ℝ} {ε : ℝ} {x v : ℝ → Vec}

private lemma scaled_rate {z : Vec} (hb : DifferentiableAt ℝ b (dilation ε z))
    (hk : DifferentiableAt ℝ k (dilation ε z)) (w : Vec) :
    momentRate (b (dilation ε z)) (k (dilation ε z)) (fderiv ℝ (b ∘ dilation ε) z)
      (fderiv ℝ (k ∘ dilation ε) z) w =
    ε * momentRate (b (dilation ε z)) (k (dilation ε z)) (fderiv ℝ b (dilation ε z))
      (fderiv ℝ k (dilation ε z)) w := by
  rw [(hb.hasFDerivAt.comp z (dilation ε).hasFDerivAt).fderiv,
    (hk.hasFDerivAt.comp z (dilation ε).hasFDerivAt).fderiv]
  have hd : dilation ε w = ε • w := rfl
  simp only [momentRate, ContinuousLinearMap.comp_apply, hd, map_smul, dotProduct_smul,
    smul_eq_mul]
  ring

/-- A single power of ε multiplies the full oscillatory rate. -/
lemma Motion.slow_rate (h : Motion (b ∘ dilation ε) (k ∘ dilation ε) x v) (t : ℝ)
    (hr : RegularAt b k (dilation ε (x t)) (v t)) :
    HasDerivAt (fun s => moment b k (dilation ε (x s)) (v s))
      (ε * oscillation (b (dilation ε (x t))) (k (dilation ε (x t)))
        (fderiv ℝ b (dilation ε (x t))) (fderiv ℝ k (dilation ε (x t))) (v t)) t := by
  refine (h.moment_deriv t).congr_deriv ?_
  simp only [Function.comp_apply]
  have hu : b (dilation ε (x t)) ⬝ᵥ b (dilation ε (x t)) = 1 := h.unit t
  rw [scaled_rate hr.dir hr.freq, rate_eq_oscillation hu hr.tangent hr.solenoidal]

/-!

## B. Cancellation along the full orbit

-/

private lemma split_deriv {f : Vec → Vec → ℝ} {z : ℝ → Vec} {t r : ℝ} {p : Vec}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (z t, v t))
    (hz : HasDerivAt z (ε • v t) t) (hv : HasDerivAt v p t)
    (hr : HasDerivAt (fun s => f (z t) (v s)) r t) :
    HasDerivAt (fun s => f (z s) (v s))
      (ε * fderiv ℝ (Function.uncurry f) (z t, v t) (v t, 0) + r) t := by
  let D := fderiv ℝ (Function.uncurry f) (z t, v t)
  have h0 : HasDerivAt (fun s => f (z t) (v s)) (D (0, p)) t :=
    HasFDerivAt.comp_hasDerivAt_of_eq (l := Function.uncurry f) (l' := D) t
      hf.hasFDerivAt ((hasDerivAt_const t (z t)).prodMk hv) rfl
  have he : D (0, p) = r := h0.unique hr
  refine (hf.hasFDerivAt.comp_hasDerivAt t (hz.prodMk hv)).congr_deriv ?_
  change D (ε • v t, p) = ε * D (v t, 0) + r
  have hp : (ε • v t, p) = ε • (v t, (0 : Vec)) + (0, p) := by
    ext <;> simp
  rw [hp, map_add, map_smul, he, smul_eq_mul]

/-- Exact second-order remainder along the original three-dimensional Lorentz trajectory. -/
lemma Motion.adiabatic_deriv (h : Motion (b ∘ dilation ε) (k ∘ dilation ε) x v) (t : ℝ)
    (hr : RegularAt b k (dilation ε (x t)) (v t)) :
    HasDerivAt (fun s => action b k ε (dilation ε (x s)) (v s))
      (-(ε ^ 2 * leakage b k (dilation ε (x t)) (v t))) t := by
  have hz : HasDerivAt (fun s => dilation ε (x s)) (ε • v t) t :=
    (dilation ε).hasFDerivAt.comp_hasDerivAt t (h.position t)
  have hf := primitive_deriv (h.unit t) (h.nz t) (h.velocity t)
    (fderiv ℝ b (dilation ε (x t))) (fderiv ℝ k (dilation ε (x t)))
  have hd := split_deriv (f := correction b k) hr.smooth hz (h.velocity t) hf
  refine ((h.slow_rate t hr).sub (hd.const_mul ε)).congr_deriv ?_
  simp only [Function.comp_apply, leakage]
  ring

end Plasma.Gyro
