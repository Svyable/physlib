/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!

# Static mirror response of a bi-Maxwellian

The magnetic moment integral gives the kinetic mirror threshold and explains the
factor of six in the double adiabatic prediction.

## i. Overview

Use field strength relative to its reference value, with reference density one.
Write `P` and `Q` for the reference perpendicular and parallel pressures and
`M` for twice the reference magnetic pressure. At fixed magnetic moment, the
static drift kinetic distribution has weight `exp (-(1 + (P/Q)(r-1)) x)`,
where `x` is the perpendicular reference energy divided by `P`. The parallel
Gaussian has been integrated out. One factor of `r` comes from the velocity
volume element and the other from the perpendicular energy.

The calculation addresses the static, long wavelength onset with cold electrons.
It assumes the stationary distribution and does not compute a kinetic growth rate.

## ii. Key results

- `FluidDynamics.MirrorResponse.pressure_eq` evaluates the pressure integral.
- `FluidDynamics.MirrorResponse.kinetic_iff` characterizes a negative pressure slope.
- `FluidDynamics.MirrorResponse.cgl_iff` derives the competing double adiabatic test.
- `FluidDynamics.MirrorResponse.disagreement_iff` identifies the full disagreement region.

## iii. Table of contents

- A. Moment integral
- B. Pressure slopes

## iv. References

* P. Hunana et al., An introductory guide to fluid models with anisotropic temperatures,
  Part 1, Sections 3 and 9.4, especially equations (3.93) and (9.44).
  [ref: hunana_cgl_2019]
-/

@[expose] public noncomputable section

namespace FluidDynamics.MirrorResponse

open MeasureTheory Set
open scoped Topology

/-!

## A. Moment integral

-/

/-- Decay coefficient of the normalized magnetic moment distribution. -/
def decay (P Q r : ℝ) : ℝ := 1 + P / Q * (r - 1)

/-- Static perpendicular pressure at field ratio `r`, on the domain of positive decay. -/
def pressure (P Q r : ℝ) : ℝ :=
  P * (r * r) * ∫ x : ℝ in Ioi 0, Real.exp (-(decay P Q r * x)) * x

/-- The first moment of the exponential weight scales as the inverse square. -/
lemma moment_eq {c : ℝ} (hc : 0 < c) :
    (∫ x : ℝ in Ioi 0, Real.exp (-(c * x)) * x) = 1 / (c * c) := by
  have h₁ : (∫ x : ℝ in Ioi 0, Real.exp (-x) * x) = 1 := by
    have h := Real.Gamma_eq_integral (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    exact h.symm
  have h := integral_comp_mul_left_Ioi' (fun x => Real.exp (-x) * x) 0 hc
  simp only [mul_zero, h₁, smul_eq_mul] at h
  rw [eq_div_iff (mul_pos hc hc).ne', mul_comm, mul_assoc, ← integral_const_mul]
  simpa only [mul_left_comm c] using h

/-- The response is finite and rational wherever the moment weight decays. -/
lemma pressure_eq {P Q r : ℝ} (h : 0 < decay P Q r) :
    pressure P Q r = P * (r * r) / (decay P Q r * decay P Q r) := by
  rw [pressure, moment_eq h, ← mul_div_assoc, mul_one]

/-!

## B. Pressure slopes

-/

/-- Perpendicular particle pressure plus magnetic pressure. -/
def total (M P Q r : ℝ) : ℝ := pressure P Q r + M * (r * r) / 2

/-- Differentiation of the integrated pressure yields the static restoring coefficient. -/
lemma hasDerivAt_total (M P Q : ℝ) :
    HasDerivAt (total M P Q) (M + 2 * P - 2 * P * (P / Q)) 1 := by
  have hd : HasDerivAt (decay P Q) (P / Q) 1 := by
    have h := (((hasDerivAt_id' (1 : ℝ)).sub_const 1).const_mul (P / Q)).const_add 1
    exact h.congr_deriv (mul_one _)
  have h₁ : decay P Q 1 = 1 := by simp [decay]
  have hs := (hasDerivAt_id' (1 : ℝ)).mul (hasDerivAt_id' 1)
  have hn : (decay P Q * decay P Q) 1 ≠ 0 := by simp [h₁]
  have h := (((hs.const_mul P).div (hd.mul hd) hn).add ((hs.const_mul M).div_const 2))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [Pi.mul_apply, h₁]
    ring
  · filter_upwards [hd.continuousAt.eventually (lt_mem_nhds (show 0 < decay P Q 1 by
      rw [h₁]; exact zero_lt_one))] with r hr
    unfold total
    rw [pressure_eq hr]
    rfl

/-- Negative static stiffness is the kinetic mirror threshold. -/
lemma kinetic_iff {M P Q : ℝ} (hq : 0 < Q) :
    deriv (total M P Q) 1 < 0 ↔ Q * (M + 2 * P) < 2 * P ^ 2 := by
  rw [(hasDerivAt_total M P Q).deriv, ← mul_lt_mul_iff_left₀ hq, zero_mul,
    sub_mul, mul_assoc (2 * P), div_mul_cancel₀ _ hq.ne']
  constructor <;> intro h <;> nlinarith

/-- For unit fractional field change and fractional density change `n`, the CGL
parallel pressure change is `Q (3 n - 2)`. Parallel force balance fixes this to
`Q - P`, and the perpendicular pressure change is `P (n + 1)`. -/
lemma cgl_iff {M P Q n : ℝ} (hq : 0 < Q) (h : Q * (3 * n - 2) = Q - P) :
    M + P * (n + 1) < 0 ↔ 3 * Q * (M + 2 * P) < P ^ 2 := by
  rw [← mul_lt_mul_iff_right₀ (show 0 < 3 * Q by positivity), mul_zero]
  have he : 3 * Q * (M + P * (n + 1)) = 3 * Q * (M + 2 * P) - P ^ 2 := by
    linear_combination P * h
  rw [he, sub_neg]

/-- Exactly the kinetic onset region missed by the CGL test, with equality at
the CGL boundary retained and equality at the kinetic boundary excluded. -/
lemma disagreement_iff {M P Q n : ℝ} (hq : 0 < Q) (h : Q * (3 * n - 2) = Q - P) :
    deriv (total M P Q) 1 < 0 ∧ 0 ≤ M + P * (n + 1) ↔
      Q * (M + 2 * P) < 2 * P ^ 2 ∧ P ^ 2 ≤ 3 * Q * (M + 2 * P) := by
  rw [kinetic_iff hq, ← not_lt, cgl_iff hq h, not_lt]

end FluidDynamics.MirrorResponse
