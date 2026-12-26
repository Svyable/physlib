/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.QuantumMechanics.MirrorEndpoints
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Closed conformal energy of a sinusoidal mirror pulse

The integrated point-split energy is evaluated by elementary primitives.

## i. Overview

The phase speed is one plus a cosine divided by 32. An arctangent with strictly
positive denominator integrates its reciprocal without branch jumps. A logarithmic
derivative reduces the anomaly to that reciprocal. The final result isolates the
remaining spectral series without any stress integrals.

## ii. Key results

- `conformal_energy` evaluates the renormalized excess.
- `agreement_iff` gives the exact arithmetic target for spectral agreement.

## iii. Table of contents

- A. Reciprocal speed
- B. Integrated energy

## iv. References

- None.
-/

@[expose] public section

namespace QuantumMechanics.DynamicalCasimir.MirrorConformal
open Real Constants MirrorPulse MirrorPulseWork MirrorAnomaly Mirror intervalIntegral
noncomputable section

/-!
## A. Reciprocal speed
-/

/-- Phase angle of the velocity modulation. -/
def angle (x : ℝ) := 2 * π * (x - 1)

/-- Positive discriminant of the reciprocal speed integral. -/
def root : ℝ := √1023

lemma root_pos : 0 < root := by unfold root; positivity

lemma root_sq : root ^ 2 = 1023 := by unfold root; exact sq_sqrt (by norm_num)

lemma slope_pos (x : ℝ) : 0 < slope x := by
  change 0 < 1 + cos (angle x) / 32
  linarith [neg_one_le_cos (angle x)]

lemma angle_deriv (x : ℝ) : HasDerivAt angle (2 * π) x := by
  simpa using! (((hasDerivAt_id' x).sub_const 1).const_mul (2 * π))

/-- Single-valued phase correction, including both endpoints. -/
def correction (x : ℝ) := arctan (sin (angle x) / (32 + root + cos (angle x)))

lemma correction_deriv (x : ℝ) :
    HasDerivAt correction (π * (1 - root / (32 + cos (angle x)))) x := by
  have hm : 0 < 32 + cos (angle x) := by linarith [neg_one_le_cos (angle x)]
  have hn : 0 < 32 + root + cos (angle x) := by linarith [root_pos]
  have hd := angle_deriv x
  have h := (hd.sin.fun_div (hd.cos.const_add (32 + root)) hn.ne').arctan
  convert h using 1
  · rfl
  change _ = 1 / (1 + (sin (angle x) / (32 + root + cos (angle x))) ^ 2) * _
  field_simp
  generalize angle x = y
  have he := sin_sq_add_cos_sq y
  have hr := root_sq
  ring_nf
  grind

lemma sin_end : sin (angle 3) = 0 := by
  rw [show angle 3 = 2 * π + 2 * π by unfold angle; ring, sin_add_two_pi, sin_two_pi]

lemma inverse_primitive (x : ℝ) :
    HasDerivAt (fun y => (y - correction y / π) * (32 / root)) (slope x)⁻¹ x := by
  convert (((hasDerivAt_id' x).sub ((correction_deriv x).div_const π)).mul_const
    (32 / root)) using 1
  change (1 + cos (angle x) / 32)⁻¹ = _
  have hr := root_pos
  have hm : 0 < 32 + cos (angle x) := by linarith [neg_one_le_cos (angle x)]
  have hn : 0 < 1 + cos (angle x) / 32 := slope_pos x
  field_simp
  ring

lemma reciprocal :
    (∫ x in (1 : ℝ)..3, (slope x)⁻¹) = 64 / root := by
  have hc : Continuous (fun x => (slope x)⁻¹) :=
    (show Continuous MirrorPulseWork.slope by unfold MirrorPulseWork.slope; fun_prop).inv₀
      (fun x ↦ (slope_pos x).ne')
  rw [integral_eq_sub_of_hasDerivAt (fun x _ ↦ inverse_primitive x) (hc.intervalIntegrable _ _)]
  simp only [correction, sin_end, show sin (angle 1) = 0 by simp [angle], zero_div, arctan_zero]
  ring

/-!
## B. Integrated energy
-/

/-- Integrated square of the sinusoidal speed. -/
def speedPrimitive (x : ℝ) :=
  (1 + 1 / 2048) * x + sin (angle x) / (32 * π) +
    sin (angle x) * cos (angle x) / (4096 * π)

lemma speed_deriv (x : ℝ) : HasDerivAt speedPrimitive (slope x ^ 2) x := by
  have h := angle_deriv x
  convert ((((hasDerivAt_id' x).const_mul (1 + 1 / 2048)).fun_add
    (h.sin.div_const (32 * π))).fun_add ((h.sin.fun_mul h.cos).div_const (4096 * π))) using 1
  · rfl
  change (1 + cos (angle x) / 32) ^ 2 = _
  field_simp
  have := sin_sq_add_cos_sq (angle x)
  grind

/-- Primitive of the squared logarithmic derivative. -/
def logPrimitive (x : ℝ) :=
  4 * π ^ 2 * ((x - correction x / π) * (32 / root) - x) - curvature x / slope x

lemma log_deriv (x : ℝ) : HasDerivAt logPrimitive ((curvature x / slope x) ^ 2) x := by
  have h := (curvature_deriv x).fun_div (slope_deriv x) (slope_pos x).ne'
  convert ((((inverse_primitive x).sub (hasDerivAt_id' x)).const_mul
    (4 * π ^ 2)).sub h) using 1
  · rfl
  · rw [show third x = 4 * π ^ 2 * (1 - slope x) by
      unfold third MirrorPulseWork.slope; ring]
    have hp := slope_pos x
    field_simp
    ring

/-- Conformal energy relative to the unit static vacuum. -/
def target : ℝ := (ℏ : ℝ) * π / 48 * (8 * (32 / root - 1) - 1 / 1024)

lemma conformal_energy :
    (∫ x in (1 : ℝ)..3, bulk (slope x) (curvature x)) + (ℏ : ℝ) * π / 24 = target := by
  have hd (x : ℝ) := ((log_deriv x).const_mul ((ℏ : ℝ) / (48 * π))).sub
    ((speed_deriv x).const_mul ((ℏ : ℝ) * π / 48))
  have hc : Continuous (fun x => bulk (slope x) (curvature x)) := by
    have hs : Continuous MirrorPulseWork.slope := by unfold MirrorPulseWork.slope; fun_prop
    have hq : Continuous curvature := by unfold curvature; fun_prop
    have hn := hq.div hs (fun x ↦ (slope_pos x).ne')
    exact ((hn.pow 2).const_mul _).sub ((hs.pow 2).const_mul _)
  unfold bulk
  rw [integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x) (hc.intervalIntegrable _ _)]
  have h₁ : sin (angle 1) = 0 := by simp [angle]
  have h₃ : curvature 3 = 0 := by change -sin (angle 3) * π / 16 = 0; rw [sin_end]; ring
  simp only [Pi.sub_apply, logPrimitive, speedPrimitive, correction, h₁, sin_end, h₃,
    show curvature 1 = 0 by simp [curvature], zero_div, arctan_zero, zero_mul]
  have hr := root_pos
  unfold target
  field_simp
  ring

/-- Exact reduction of the pulse comparison to an algebraic value. -/
lemma agreement_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {w : (n : ℕ) → Fin n → H} (hw : ∀ n, Orthonormal ℂ (w n)) :
    Filter.Tendsto (fun n => stored (MirrorEndpoints.spectral (hw n)) 1 3) Filter.atTop
      (nhds (stored (fun x => stress (slope x) (curvature x) (third x)) 1 3)) ↔
      (∑' k, channel out k) = target := by
  rw [MirrorEndpoints.stress_iff, conformal_energy]

end
end QuantumMechanics.DynamicalCasimir.MirrorConformal
