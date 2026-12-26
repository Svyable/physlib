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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# All-time magnetic moment stability in a shear field

An exact invariant removes the time horizon for a rotating field of unit strength.

## i. Overview

Consider a horizontal unit magnetic field whose direction turns linearly with
height. The pitch parameter ε can have either sign. The Lorentz equation
couples the parallel speed to the derivative of the vertical kinetic energy.
Their weighted sum is conserved, giving an all-time bound on moment variation
without a compact spatial region or a bound on elapsed time.

## ii. Key results

- `shear_invariant` conserves parallel speed plus ε times vertical kinetic energy.
- `shear_moment_eq` gives the exact moment change between any two times.
- `shear_stability` bounds that change using only the shear and the initial energy.

## iii. Table of contents

- A. Exact invariant
- B. Uniform stability

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics.
  [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public noncomputable section

namespace Plasma.Gyro

open Matrix Real

/-!

## A. Exact invariant

-/

/-- A rotating horizontal field with constant magnitude. -/
def shear (ε : ℝ) (z : Vec) : Vec := ![cos (ε * z 2), sin (ε * z 2), 0]

/-- The signed parallel velocity of the particle in the shear field. -/
def pitchSpeed (ε : ℝ) (x v : ℝ → Vec) (t : ℝ) := v t ⬝ᵥ shear ε (x t)

variable {ε : ℝ} {x v : ℝ → Vec}

private lemma shear_deriv (h : Motion (shear ε) (fun _ => 1) x v) (t : ℝ) :
    HasDerivAt (fun s => shear ε (x s))
      (![-sin (ε * x t 2) * (ε * v t 2), cos (ε * x t 2) * (ε * v t 2), 0] : Vec) t := by
  have hd := ((hasDerivAt_pi.mp (h.position t)) 2).const_mul ε
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact (Real.hasDerivAt_cos _).comp t hd
  · exact (Real.hasDerivAt_sin _).comp t hd
  · exact hasDerivAt_const t 0

/-- Exact exchange between parallel velocity and vertical kinetic energy. -/
lemma shear_invariant (h : Motion (shear ε) (fun _ => 1) x v) (t s : ℝ) :
    pitchSpeed ε x v t + ε * (v t 2 * v t 2) / 2 =
      pitchSpeed ε x v s + ε * (v s 2 * v s 2) / 2 := by
  let f (r : ℝ) := pitchSpeed ε x v r + ε * (v r 2 * v r 2) / 2
  have hz (r : ℝ) : HasDerivAt f 0 r := by
    have hv := h.velocity r
    have hw := (hasDerivAt_pi.mp hv) 2
    refine ((pairing_deriv hv (shear_deriv h r)).add
      (((hw.mul hw).const_mul ε).div_const 2)).congr_deriv ?_
    simp only [vec3_dotProduct]
    simp [shear, cross_apply]
    ring
  exact is_const_of_deriv_eq_zero (f := f) (fun r => (hz r).differentiableAt)
    (fun r => (hz r).deriv) t s

/-!

## B. Uniform stability

-/

/-- Exact moment change between any two times. -/
lemma shear_moment_eq (h : Motion (shear ε) (fun _ => 1) x v) (t s : ℝ) :
    moment (shear ε) (fun _ => 1) (x t) (v t) -
      moment (shear ε) (fun _ => 1) (x s) (v s) =
    ε * (v t 2 ^ 2 - v s 2 ^ 2) * (pitchSpeed ε x v t + pitchSpeed ε x v s) / 4 := by
  have he := shear_invariant h t s
  unfold moment
  rw [h.energy_eq t, h.energy_eq s]
  change 1 * (_ - pitchSpeed ε x v t ^ 2) / 2 - 1 * (_ - pitchSpeed ε x v s ^ 2) / 2 = _
  linear_combination -(pitchSpeed ε x v t + pitchSpeed ε x v s) / 2 * he

private lemma sq_nonneg_cartesian (u : Vec) : 0 ≤ u ⬝ᵥ u := by
  rw [vec3_dotProduct]
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]

private lemma speed_bounds (h : Motion (shear ε) (fun _ => 1) x v)
    {V : ℝ} (hV : 0 ≤ V) (hv : v 0 ⬝ᵥ v 0 ≤ V ^ 2) (s : ℝ) :
    |pitchSpeed ε x v s| ≤ V ∧ v s 2 ^ 2 ≤ V ^ 2 := by
  have he := (h.energy_eq s).trans_le hv
  constructor
  · have hu := sq_nonneg_cartesian (v s ⨯₃ shear ε (x s))
    rw [cross_dot_cross, h.unit s, dotProduct_comm (shear ε (x s))] at hu
    apply le_of_sq_le_sq _ hV
    rw [sq_abs, pitchSpeed]
    nlinarith
  · rw [vec3_dotProduct] at he
    nlinarith [sq_nonneg (v s 0), sq_nonneg (v s 1)]

/-- Uniform stability at every time, for either sign of the shear. -/
lemma shear_stability (h : Motion (shear ε) (fun _ => 1) x v)
    {V : ℝ} (hV : 0 ≤ V) (hv : v 0 ⬝ᵥ v 0 ≤ V ^ 2) (t s : ℝ) :
    |moment (shear ε) (fun _ => 1) (x t) (v t) -
      moment (shear ε) (fun _ => 1) (x s) (v s)| ≤ |ε| * V ^ 3 / 2 := by
  obtain ⟨ht, ht'⟩ := speed_bounds h hV hv t
  obtain ⟨hs, hs'⟩ := speed_bounds h hV hv s
  have hd : |v t 2 ^ 2 - v s 2 ^ 2| ≤ V ^ 2 := by
    rw [abs_le]
    constructor <;> linarith [sq_nonneg (v t 2), sq_nonneg (v s 2)]
  have hp := (abs_add_le (pitchSpeed ε x v t) (pitchSpeed ε x v s)).trans (add_le_add ht hs)
  rw [shear_moment_eq h, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hb := mul_le_mul (mul_le_mul_of_nonneg_left hd (abs_nonneg ε)) hp (abs_nonneg _)
    (mul_nonneg (abs_nonneg _) (sq_nonneg _))
  linarith

end Plasma.Gyro
