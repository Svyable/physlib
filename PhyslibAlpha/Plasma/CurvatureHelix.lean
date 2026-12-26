/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.CurvatureDrift
public import PhyslibAlpha.Plasma.RadialProfile
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Exact curvature transport on a magnetic helix

A nonzero curvature example with a signed axial drift and a sharp wall test.

## i. Overview

Take an azimuthal magnetic field proportional to the distance from the axis.
On the unit cylinder its direction is unit length. Horizontal circular motion
at unit angular speed and vertical motion at the reciprocal frequency solve
the full Lorentz equations. Curvature accounts for all axial transport.

The wall is a plane perpendicular to the axis. This tests the local transport
mechanism and the resonant lifetime formula in a cylindrical geometry.

## ii. Key results

- `motion` verifies the three components of magnetic acceleration.
- `axial_bend` recovers the signed axial velocity from field-line curvature.
- `axial_residual` proves exact cancellation of the projected remainder.
- `survival_iff` identifies the resonant lifetime of the actual particle.

## iii. Table of contents

- A. Exact orbit
- B. Projected drift and lifetime

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics.
  [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public noncomputable section

namespace Plasma.Gyro.Helix

open Matrix Set Real

/-!

## A. Exact orbit

-/

/-- Azimuthal field, normalized on the unit cylinder. -/
def azimuth : Vec →L[ℝ] Vec :=
  ContinuousLinearMap.pi ![-(ContinuousLinearMap.proj 1 : Vec →L[ℝ] ℝ),
    (ContinuousLinearMap.proj 0 : Vec →L[ℝ] ℝ), 0]

private lemma field (z : Vec) : azimuth z = ![-z 1, z 0, 0] := by
  funext i
  fin_cases i <;> rfl

/-- Helix of pitch `2πk`. -/
def path (k t : ℝ) : Vec := ![cos t, sin t, k * t]

/-- Tangent to the helix. -/
def tangent (k t : ℝ) : Vec := ![-sin t, cos t, k]

/-- Exact magnetic trajectory for either sign of reciprocal frequency. -/
lemma motion {k : ℝ} (hk : k ≠ 0) :
    Motion azimuth (fun _ => k) (path k) (tangent k) where
  unit t := by
    rw [field, vec3_dotProduct]
    simp [path]
    nlinarith [sin_sq_add_cos_sq t]
  nz _ := hk
  dir _ := azimuth.hasFDerivAt.differentiableAt
  freq _ := differentiableAt_const _
  position t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasDerivAt_cos t
    · exact hasDerivAt_sin t
    · exact hasDerivAt_const_mul (x := t) k
  velocity t := by
    have he : k⁻¹ • (tangent k t ⨯₃ azimuth (path k t)) =
        (![-cos t, -sin t, 0] : Vec) := by
      rw [field]
      funext i
      fin_cases i <;> simp [tangent, path, cross_apply, hk]
      field_simp
      ring
    rw [he]
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact (hasDerivAt_sin t).neg
    · exact hasDerivAt_cos t
    · exact hasDerivAt_const t k

/-!

## B. Projected drift and lifetime

-/

private lemma parallel_speed (k t : ℝ) :
    tangent k t ⬝ᵥ azimuth (path k t) = 1 := by
  rw [field, vec3_dotProduct]
  simp [path, tangent]
  nlinarith [sin_sq_add_cos_sq t]

/-- The parallel velocity has zero axial component while curvature gives exactly `k`. -/
lemma axial_bend (k t : ℝ) :
    bend azimuth (fun _ => k) (path k t) (tangent k t) 2 = k := by
  rw [bend, parallel_speed, curvature, azimuth.hasFDerivAt.fderiv]
  have he : (azimuth (path k t) ⨯₃ azimuth (azimuth (path k t))) 2 = 1 := by
    simp [field, path, cross_apply]
    nlinarith [sin_sq_add_cos_sq t]
  rw [Pi.smul_apply, he, smul_eq_mul, one_pow, one_mul, mul_one]

/-- The gyro-offset is horizontal, so the particle and centre share an axial label. -/
lemma centre_height (k t : ℝ) :
    centre azimuth (fun _ => k) (path k) (tangent k) t 2 = k * t := by
  simp [centre, weight, field, path, tangent, cross_apply]
  ring

/-- The axial component of the omitted transverse terms vanishes identically. -/
lemma axial_residual {k : ℝ} (hk : k ≠ 0) (t : ℝ) :
    residual azimuth (fun _ => k) (path k t) (tangent k t) 2 = 0 := by
  have hd := (hasDerivAt_pi.mp ((motion hk).centre_deriv t)) 2
  simp only [centre_height, Pi.add_apply, transport, axial_bend] at hd
  have hz : along (azimuth (path k t)) (tangent k t) 2 = 0 := by
    simp [along, field]
  have he := hd.unique (hasDerivAt_const_mul (x := t) k)
  rw [hz] at he
  linarith

/-- Exact first contact with an axial wall for positive pitch. -/
lemma survival_iff {k T : ℝ} (hk : 0 < k) (hT : 0 ≤ T) (R : ℝ) :
    (∀ t ∈ Icc 0 T, path k t 2 < R) ↔ Stellarator.Confined 0 k R T := by
  rw [Stellarator.resonant_lifetime hk hT, lt_div_iff₀ hk, mul_comm T]
  constructor
  · intro h
    exact h T (right_mem_Icc.mpr hT)
  · intro h t ht
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht.2 hk.le) h

end Plasma.Gyro.Helix
