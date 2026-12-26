/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.BoundaryInventory
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!

# Lorentz characteristics in a uniform magnetic field

Planar cyclotron motion transports a collisionless density and preserves phase volume.

## i. Overview

Identify the plane normal to a constant magnetic field with the complex numbers.
Use the ordering (velocity, position) and the signed frequency `ω = -q B / m`.
Multiplication by `I` rotates a vector counterclockwise through a right angle.
With no electric field the equations are `v' = ω I v` and `x' = v`.

We work in the magnetized case `ω ≠ 0`. A characteristic rotates its velocity and
translates its position by the change in velocity divided by `ω I`. Rotation preserves
velocity area and each translation preserves position area. The resulting product
measure is the reference measure for the boundary inventory.

## ii. Key results

- `hasDerivAt_orbit` verifies both Lorentz equations.
- `constant_along_orbit` transports classical solutions of the collisionless equation.
- `measurePreserving_orbit` establishes phase volume conservation.
- `boundary_balance` computes the endpoint mass balance from the initial density.

## iii. Table of contents

- A. Planar characteristics
- B. Collisionless transport
- C. Phase volume and boundary mass

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics.
  [ref: gurnett_bhattacharjee_2017]
* D. R. Nicholson, Introduction to Plasma Theory. [ref: nicholson_1983]
-/

@[expose] public noncomputable section

namespace Plasma.Cyclotron

open MeasureTheory
open scoped ENNReal

/-!

## A. Planar characteristics

-/

/-- The complex coefficient in the transverse acceleration. -/
def rate (ω : ℝ) : ℂ := ω * Complex.I

/-- The unit rotation acting on the transverse velocity. -/
def spin (ω t : ℝ) : ℂ := Complex.exp ((↑(ω * t) : ℂ) * Complex.I)

/-- The magnetized characteristic at elapsed time `t`. The physical interpretation
requires nonzero frequency. -/
def orbit (ω t : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (spin ω t * p.1, p.2 + (spin ω t * p.1 / rate ω - p.1 / rate ω))

lemma norm_spin (ω t : ℝ) : ‖spin ω t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma orbit_zero (ω : ℝ) (p : ℂ × ℂ) : orbit ω 0 p = p := by
  simp [orbit, spin]

/-- Backward tracing recovers both the initial velocity and the initial position. -/
lemma orbit_leftInverse (ω t : ℝ) : Function.LeftInverse (orbit ω (-t)) (orbit ω t) := by
  have h (v : ℂ) : spin ω (-t) * (spin ω t * v) = v := by
    rw [← mul_assoc]
    unfold spin
    rw [mul_neg, Complex.ofReal_neg, neg_mul, Complex.exp_neg,
      inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul]
  rintro ⟨v, x⟩
  simp only [orbit, h, Prod.mk.injEq, true_and]
  ring

/-- The exact derivative is the Lorentz phase vector evaluated at the moving point. -/
lemma hasDerivAt_orbit {ω : ℝ} (hω : ω ≠ 0) (p : ℂ × ℂ) (t : ℝ) :
    HasDerivAt (fun s => orbit ω s p)
      (rate ω * (orbit ω t p).1, (orbit ω t p).1) t := by
  have hn : rate ω ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hω) Complex.I_ne_zero
  have hv : HasDerivAt (fun s => spin ω s * p.1) (rate ω * (spin ω t * p.1)) t := by
    have hd := ((hasDerivAt_const_mul (x := t) ω).ofReal_comp.mul_const Complex.I).cexp
    refine (hd.mul_const p.1).congr_deriv ?_
    unfold spin rate
    ring
  have hx := ((hv.div_const (rate ω)).sub_const (p.1 / rate ω)).const_add p.2
  rw [mul_div_cancel_left₀ _ hn] at hx
  exact hv.prodMk hx

/-!

## B. Collisionless transport

-/

/-- The force enters through the velocity derivative of the distribution. -/
def SolvesTransport (ω : ℝ) (f : ℝ × ℂ × ℂ → ℝ) : Prop :=
  Differentiable ℝ f ∧ ∀ t v x, fderiv ℝ f (t, v, x) (1, rate ω * v, v) = 0

/-- A classical solution is transported without change along every characteristic
starting at any initial time. -/
lemma constant_along_orbit {ω : ℝ} (hω : ω ≠ 0) {f : ℝ × ℂ × ℂ → ℝ}
    (hf : SolvesTransport ω f) (p : ℂ × ℂ) (a t : ℝ) :
    f (a + t, orbit ω t p) = f (a, p) := by
  let r : ℝ → ℝ × ℂ × ℂ := fun s => (a + s, orbit ω s p)
  have hz (s : ℝ) : HasDerivAt (f ∘ r) 0 s := by
    have hr : HasDerivAt r (1, rate ω * (orbit ω s p).1, (orbit ω s p).1) s :=
      ((hasDerivAt_id' s).const_add a).prodMk (hasDerivAt_orbit hω p s)
    exact ((hf.1 (r s)).hasFDerivAt.comp_hasDerivAt s hr).congr_deriv
      (hf.2 (a + s) (orbit ω s p).1 (orbit ω s p).2)
  have he := is_const_of_deriv_eq_zero (f := f ∘ r) (fun s => (hz s).differentiableAt)
    (fun s => (hz s).deriv) t 0
  simpa [r, orbit_zero] using he

/-!

## C. Phase volume and boundary mass

-/

/-- The velocity rotation and the velocity-dependent position shift preserve
four-dimensional Lebesgue measure. -/
lemma measurePreserving_orbit (ω t : ℝ) :
    MeasurePreserving (orbit ω t) (volume.prod volume) (volume.prod volume) := by
  have hr : MeasurePreserving (fun v : ℂ => spin ω t * v) volume volume :=
    (rotation (Circle.exp (ω * t))).measurePreserving
  refine hr.skew_product
    (g := fun v x => x + (spin ω t * v / rate ω - v / rate ω)) ?_ ?_
  · unfold Function.uncurry
    fun_prop
  · exact ae_of_all _ fun v => (measurePreserving_add_right volume
      (spin ω t * v / rate ω - v / rate ω)).map_eq

/-- The transported mass in a phase region accounts for both crossing directions. -/
lemma boundary_balance (ω t : ℝ) {f : ℂ × ℂ → ℝ≥0∞} (hf : Measurable f)
    {s : Set (ℂ × ℂ)} (hs : MeasurableSet s) :
    (∫⁻ p in s, f (orbit ω (-t) p) ∂(volume.prod volume)) +
        ((volume.prod volume).withDensity f) (s \ (orbit ω t ⁻¹' s)) =
      (∫⁻ p in s, f p ∂(volume.prod volume)) +
        ((volume.prod volume).withDensity f) ((orbit ω t ⁻¹' s) \ s) :=
  transport_balance (measurePreserving_orbit ω t) (measurePreserving_orbit ω (-t)).measurable
    (orbit_leftInverse ω t) hf hs

end Plasma.Cyclotron
