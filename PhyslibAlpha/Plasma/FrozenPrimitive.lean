/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.SecondAction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!

# A second primitive from the frozen velocity circle

A weighted phase integral solves the second rotation equation for zero mean leakage.

## i. Overview

At a fixed spatial point rotate the velocity around the unit field direction.
An angular translation of a weighted integral differentiates to an endpoint
term minus the mean. This removes the need to guess a second primitive.
Joint differentiability of the resulting integral and vanishing mean on
the relevant circles remain explicit hypotheses.

## ii. Key results

- `weighted_deriv` computes the rotation derivative including the mean term.
- `circle_second` constructs the second correction used in the stability theorem.

## iii. Table of contents

- A. Translation of the weighted integral
- B. Frozen Lorentz rotation

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics.
  [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public noncomputable section

namespace Plasma.Gyro

open Matrix Real intervalIntegral

/-!

## A. Translation of the weighted integral

-/

private lemma moving_integral {F : ℝ → ℝ} (hf : Continuous F) (T : ℝ) :
    HasDerivAt (fun t => ∫ x in t..(t + T), F x) (F T - F 0) 0 := by
  have hd := ((hf.integral_hasStrictDerivAt 0 (0 + T)).hasDerivAt.comp 0
    ((hasDerivAt_id' (0 : ℝ)).add_const T)).sub
    (hf.integral_hasStrictDerivAt 0 0).hasDerivAt
  have he : (fun t => ∫ x in t..(t + T), F x) =
      (fun t => (∫ x in (0 : ℝ)..(t + T), F x) - ∫ x in (0 : ℝ)..t, F x) := by
    funext t
    exact (integral_interval_sub_left (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)).symm
  rw [he]
  simpa only [Function.comp_def, zero_add, mul_one] using hd

/-- The linear weight extracts the endpoint value minus the average after normalization. -/
lemma weighted_deriv {F : ℝ → ℝ} (hf : Continuous F) (T : ℝ) :
    HasDerivAt (fun t => ∫ s in (0 : ℝ)..T, s * F (s + t))
      (T * F T - ∫ x in (0 : ℝ)..T, F x) 0 := by
  have hg : Continuous (fun x => x * F x) := continuous_id.mul hf
  have he : (fun t => ∫ s in (0 : ℝ)..T, s * F (s + t)) =
      (fun t => (∫ x in t..(t + T), x * F x) - t * ∫ x in t..(t + T), F x) := by
    funext t
    rw [← integral_const_mul, ← integral_sub (hg.intervalIntegrable _ _)
      ((continuous_const.mul hf).intervalIntegrable _ _)]
    have hi := integral_comp_add_right (a := 0) (b := T) (fun x => x * F x - t * F x) t
    rw [zero_add, add_comm T] at hi
    rw [← hi]
    apply integral_congr
    intro x _
    ring
  rw [he]
  refine ((moving_integral hg T).sub ((hasDerivAt_id' (0 : ℝ)).mul
    (moving_integral hf T))).congr_deriv ?_
  simp

/-!

## B. Frozen Lorentz rotation

-/

/-- Right cross product convention for the rotation in the Lorentz equation. -/
def frozen (d w : Vec) (t : ℝ) : Vec :=
  w + sin t • (w ⨯₃ d) + (1 - cos t) • ((w ⨯₃ d) ⨯₃ d)

/-- The generator at zero angle is the magnetic velocity vector up to frequency. -/
lemma frozen_deriv (d w : Vec) :
    HasDerivAt (frozen d w) (w ⨯₃ d) 0 := by
  refine (((hasDerivAt_const (0 : ℝ) w).add ((hasDerivAt_sin 0).smul_const (w ⨯₃ d))).add
    (((hasDerivAt_cos 0).const_sub 1).smul_const ((w ⨯₃ d) ⨯₃ d))).congr_deriv ?_
  simp

/-- Unit directions give an additive action of phase. -/
lemma frozen_add {d : Vec} (hd : d ⬝ᵥ d = 1) (w : Vec) (s t : ℝ) :
    frozen d (frozen d w t) s = frozen d w (s + t) := by
  have hj : ((w ⨯₃ d) ⨯₃ d) ⨯₃ d = -(w ⨯₃ d) := by
    rw [cross_cross_eq_smul_sub_smul w d d, hd, one_smul]
    simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, cross_self,
      smul_zero, zero_sub]
  simp only [frozen, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, hj,
    map_neg, LinearMap.neg_apply, sin_add, cos_add]
  module

/-- Phase-weighted integral of the spatial leakage with reciprocal frequency scaling. -/
def circlePrimitive (b : Vec → Vec) (k : Vec → ℝ) (y : Vec × Vec) : ℝ :=
  k y.1 / (2 * π) * ∫ s in (0 : ℝ)..(2 * π),
    s * leakage b k y.1 (frozen (b y.1) y.2 s)

/-- Vanishing mean and regularity imply the frozen equation for the explicit integral. -/
lemma circle_second {b : Vec → Vec} {k : Vec → ℝ} {z w : Vec}
    (hr : RegularAt b k z w) (hd : b z ⬝ᵥ b z = 1) (hk : k z ≠ 0)
    (hf : Continuous (fun t => leakage b k z (frozen (b z) w t)))
    (hm : (∫ t in (0 : ℝ)..(2 * π), leakage b k z (frozen (b z) w t)) = 0)
    (hp : DifferentiableAt ℝ (circlePrimitive b k) (z, w)) :
    SecondAt b k (circlePrimitive b k) z w := by
  refine ⟨hr, hp, ?_⟩
  have hz : frozen (b z) w 0 = w := by simp [frozen]
  have ht : frozen (b z) w (2 * π) = w := by simp [frozen]
  have hv := (hasDerivAt_const (0 : ℝ) z).prodMk (frozen_deriv (b z) w)
  have ha := hp.hasFDerivAt.comp_hasDerivAt_of_eq 0 hv (by simp [hz])
  have hb : HasDerivAt (fun t => circlePrimitive b k (z, frozen (b z) w t))
      (k z / (2 * π) * (2 * π * leakage b k z w)) 0 := by
    have hc := (weighted_deriv hf (2 * π)).const_mul (k z / (2 * π))
    simp only [hm, ht, sub_zero] at hc
    simp only [circlePrimitive, frozen_add hd]
    exact hc
  have hu := ha.unique hb
  rw [show ((0 : Vec), (k z)⁻¹ • (w ⨯₃ b z)) =
    (k z)⁻¹ • ((0 : Vec), w ⨯₃ b z) by ext <;> simp, map_smul, smul_eq_mul, hu]
  field_simp

end Plasma.Gyro
