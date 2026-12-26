/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.EquationOfMotion
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring

/-!

# Transverse motion in an axial magnetic field

Two scalar velocity equations give exact confinement integrals for a charged particle.

## i. Overview

Take a magnetic field parallel to the third coordinate axis with no electric field.
Along a trajectory the signed angular frequency is the axial field component times
charge divided by mass. The velocity in the first two coordinates rotates at this
instantaneous rate. The speed in that plane is constant even when the field varies
in space and time. The axial velocity need not vanish.

When the frequency depends only on the first coordinate, its spatial primitive
has units of velocity. Adding it to the second velocity gives a conserved quantity.
The argument uses the original particle position throughout.

## ii. Key results

- `IsSolution.transverseMotion` projects the three-dimensional Lorentz equations.
- `TransverseMotion.speed_sq` conserves the squared speed across the field.
- `TransverseMotion.flux_integral` gives the translation invariant per unit mass.

## iii. Table of contents

- A. Projection of the Lorentz equations
- B. First integrals

## iv. References

* For the force law see `ChargedParticle.EquationOfMotion` in this library.
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.ChargedParticle

open Time Electromagnetism Matrix

/-!

## A. Projection of the Lorentz equations

-/

/-- First coordinate `X` and transverse velocities `U` and `W` at signed frequency `Ω`.
The real time parameter is the coordinate given by `Time.toRealCLE`. -/
structure TransverseMotion (Ω X U W : ℝ → ℝ) : Prop where
  /-- Velocity in the first direction. -/
  position : ∀ t, HasDerivAt X (U t) t
  /-- First component of the magnetic acceleration. -/
  first : ∀ t, HasDerivAt U (Ω t * W t) t
  /-- Second component of the magnetic acceleration. -/
  second : ∀ t, HasDerivAt W (-(Ω t) * U t) t

/-- An axial field along a Lorentz solution gives the transverse equations exactly. -/
lemma IsSolution.transverseMotion {S : ChargedParticle} {B : MagneticField} {x : Time → Space}
    (h : S.IsSolution 0 B x) (h₀ : ∀ t, B t (x t) 0 = 0) (h₁ : ∀ t, B t (x t) 1 = 0) :
    TransverseMotion
      (fun r => S.charge / S.mass * B (toRealCLE.symm r) (x (toRealCLE.symm r)) 2)
      (fun r => x (toRealCLE.symm r) 0)
      (fun r => ∂ₜᵥ x (toRealCLE.symm r) 0)
      (fun r => ∂ₜᵥ x (toRealCLE.symm r) 1) := by
  have hv (i : Fin 3) (r : ℝ) : HasDerivAt (fun s => ∂ₜᵥ x (toRealCLE.symm s) i)
      (∂ₜ (∂ₜᵥ x) (toRealCLE.symm r) i) r := by
    rw [← Time.deriv_euclid h.differentiable_velocity]
    exact Time.hasDerivAt_comp_toRealCLE_symm (fun t => ∂ₜᵥ x t i) r
      ((EuclideanSpace.proj i).differentiable.comp h.differentiable_velocity _)
  constructor
  · intro r
    rw [Time.derivVec_space h.differentiable_position]
    exact Time.hasDerivAt_comp_toRealCLE_symm (fun t => x t 0) r
      ((Space.eval_differentiable 0).comp h.differentiable_position _)
  · intro r
    refine (hv 0 r).congr_deriv ?_
    rw [h.acceleration_eq]
    simp [lorentzForce, cross_apply, h₁, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  · intro r
    refine (hv 1 r).congr_deriv ?_
    rw [h.acceleration_eq]
    simp [lorentzForce, cross_apply, h₀, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-!

## B. First integrals

-/

namespace TransverseMotion

variable {Ω X U W : ℝ → ℝ}

/-- The magnetic rotation conserves transverse speed for arbitrary time dependence. -/
lemma speed_sq (h : TransverseMotion Ω X U W) (t s : ℝ) :
    U t ^ 2 + W t ^ 2 = U s ^ 2 + W s ^ 2 := by
  have hd (r : ℝ) : HasDerivAt (fun a => U a ^ 2 + W a ^ 2) 0 r := by
    refine (((h.first r).fun_pow 2).add ((h.second r).fun_pow 2)).congr_deriv ?_
    ring
  exact is_const_of_deriv_eq_zero (f := fun a => U a ^ 2 + W a ^ 2)
    (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) t s

/-- In a static slab the spatial primitive of the frequency compensates the second velocity. -/
lemma flux_integral (h : TransverseMotion Ω X U W) {F : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt F (Ω t) (X t)) (t s : ℝ) :
    W t + F (X t) = W s + F (X s) := by
  have hd (r : ℝ) : HasDerivAt (fun a => W a + F (X a)) 0 r := by
    refine ((h.second r).add ((hf r).comp r (h.position r))).congr_deriv ?_
    ring
  exact is_const_of_deriv_eq_zero (f := fun a => W a + F (X a))
    (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) t s

end TransverseMotion

end ClassicalMechanics.ChargedParticle
