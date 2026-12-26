/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.MomentBalance
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!

# The first magnetic moment correction

An explicit primitive for the rapidly oscillating part of the moment rate.

## i. Overview

Freeze the spatial coefficients at a point of the trajectory, retaining the
Lorentz acceleration there. The transverse velocity and its quarter turn rotate
into each other. Linear terms integrate by a quarter turn and multiplication
by reciprocal frequency. The symmetric quadratic term rotates twice as fast.

The resulting polynomial correction is defined also on field-aligned velocities.
Its velocity derivative along the magnetic acceleration equals the oscillation
in the moment balance.

## ii. Key results

- `quadrature_deriv` differentiates both transverse quadratures with frozen direction.
- `primitive_deriv` solves the rotation equation at any one time.
- `Motion.frozen_deriv` evaluates the correction at the actual particle position.

## iii. Table of contents

- A. Frozen velocity derivatives
- B. Primitive of the oscillation

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics.
  [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public noncomputable section

namespace Plasma.Gyro

open Matrix

/-!

## A. Frozen velocity derivatives

-/

variable {d : Vec} {c t : ℝ} {v : ℝ → Vec}

private lemma cross_const {w : Vec} (hv : HasDerivAt v w t) (d : Vec) :
    HasDerivAt (fun s => v s ⨯₃ d) (w ⨯₃ d) t := by
  have h (i j : Fin 3) := (((hasDerivAt_pi.mp hv) i).mul_const (d j)).sub
    (((hasDerivAt_pi.mp hv) j).mul_const (d i))
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact h 1 2
  · exact h 2 0
  · exact h 0 1

private lemma frozen_parallel (hv : HasDerivAt v (c⁻¹ • (v t ⨯₃ d)) t) :
    HasDerivAt (fun s => v s ⬝ᵥ d) 0 t := by
  refine (pairing_deriv hv (hasDerivAt_const t d)).congr_deriv ?_
  rw [smul_dotProduct, dotProduct_comm _ d, dot_cross_self, smul_zero, dotProduct_zero, add_zero]

/-- At a fixed spatial point, the transverse quadratures generate each other. -/
lemma quadrature_deriv (hd : d ⬝ᵥ d = 1) (hv : HasDerivAt v (c⁻¹ • (v t ⨯₃ d)) t) :
    HasDerivAt (fun s => transverse d (v s)) (c⁻¹ • (v t ⨯₃ d)) t ∧
    HasDerivAt (fun s => v s ⨯₃ d) (-(c⁻¹ • transverse d (v t))) t := by
  constructor
  · refine (hv.sub ((frozen_parallel hv).smul_const d)).congr_deriv ?_
    rw [zero_smul, sub_zero]
  · refine (cross_const hv d).congr_deriv ?_
    rw [map_smul, LinearMap.smul_apply, cross_cross_eq_smul_sub_smul, hd,
      one_smul, transverse, along, ← smul_neg, neg_sub]

private lemma frozen_energy (hv : HasDerivAt v (c⁻¹ • (v t ⨯₃ d)) t) :
    HasDerivAt (fun s => v s ⬝ᵥ v s) 0 t := by
  refine (pairing_deriv hv hv).congr_deriv ?_
  rw [smul_dotProduct, dotProduct_smul, dotProduct_comm _ (v t), dot_self_cross,
    smul_zero, add_zero]

/-!

## B. Primitive of the oscillation

-/

/-- First and second harmonic primitives with the spatial coefficients held fixed. -/
def gyroPrimitive (d : Vec) (c : ℝ) (L : Vec →L[ℝ] Vec) (a : Vec →L[ℝ] ℝ) (w : Vec) : ℝ :=
  let p := transverse d w
  let j := w ⨯₃ d
  let u := w ⬝ᵥ d
  (-c) * ((w ⬝ᵥ w - u * u) / 2) * a j +
    c ^ 2 * (u * u) * (j ⬝ᵥ L d) + c ^ 2 * u / 4 * (j ⬝ᵥ L p + p ⬝ᵥ L j)

/-- At arbitrary pitch, magnetic acceleration differentiates the primitive to
the oscillatory rate. No assumption on the spatial derivatives is needed here. -/
lemma primitive_deriv (hd : d ⬝ᵥ d = 1) (hc : c ≠ 0)
    (hv : HasDerivAt v (c⁻¹ • (v t ⨯₃ d)) t) (L : Vec →L[ℝ] Vec) (a : Vec →L[ℝ] ℝ) :
    HasDerivAt (fun s => gyroPrimitive d c L a (v s)) (oscillation d c L a (v t)) t := by
  obtain ⟨hp, hj⟩ := quadrature_deriv hd hv
  have hu := frozen_parallel hv
  have he := ((frozen_energy hv).sub (hu.mul hu)).div_const 2
  have h₁ := (he.const_mul (-c)).mul (a.hasFDerivAt.comp_hasDerivAt t hj)
  have h₂ := ((hu.mul hu).const_mul (c ^ 2)).mul (pairing_deriv hj (hasDerivAt_const t (L d)))
  have h₃ := ((hu.const_mul (c ^ 2)).div_const 4).mul
    ((pairing_deriv hj (L.hasFDerivAt.comp_hasDerivAt t hp)).add
      (pairing_deriv hp (L.hasFDerivAt.comp_hasDerivAt t hj)))
  refine ((h₁.add h₂).add h₃).congr_deriv ?_
  simp only [oscillation, Function.comp_apply, Pi.sub_apply, Pi.mul_apply, Pi.add_apply,
    map_neg, map_smul, neg_dotProduct,
    dotProduct_neg, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_zero,
    mul_zero, zero_mul, zero_add, add_zero, sub_zero, zero_div]
  field_simp
  ring

/-- Local correction with the field and its first spatial derivatives sampled at `z`. -/
def correction (b : Vec → Vec) (k : Vec → ℝ) (z w : Vec) : ℝ :=
  gyroPrimitive (b z) (k z) (fderiv ℝ b z) (fderiv ℝ k z) w

/-- Only the velocity argument varies in this derivative. -/
lemma Motion.frozen_deriv {b : Vec → Vec} {k : Vec → ℝ} {x : ℝ → Vec}
    (h : Motion b k x v) (s : ℝ) :
    HasDerivAt (fun r => correction b k (x s) (v r))
      (oscillation (b (x s)) (k (x s)) (fderiv ℝ b (x s)) (fderiv ℝ k (x s)) (v s)) s :=
  primitive_deriv (h.unit s) (h.nz s) (h.velocity s) _ _

end Plasma.Gyro
