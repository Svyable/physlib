/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhyslibAlpha.Relativity.General.Metrics.Linearized.PlaneWaveBound
public import PhyslibAlpha.Relativity.General.Metrics.Linearized.PlaneWaveVacuum

/-!
# Sharpness of the plane wave memory bound

No smaller constant bounds memory for all C² vacuum plane waves.

## i. Overview

On the interval from minus one to one a rounded tent gives the strain rate.
The rounding keeps the tidal amplitude bounded by one. Its integrated strain
approaches two as the rounding parameter tends to zero. This proves optimality
without using a discontinuous curvature or assuming an extremizer exists.

## ii. Key results

- `strain_change_sharp` exhibits vacuum waves violating every smaller coefficient.

## iii. Table of contents

- A. A smooth strain rate
- B. Displacement estimate
- C. Sharpness

## iv. References

* Direct calculation for the plane waves defined in `Linearized.PlaneWave`.
-/

@[expose] public section

namespace GeneralRelativity.Metrics.Linearized.PlaneWave

open scoped SpaceTime

open Set

/-!
## A. A smooth strain rate
-/

/-- A rounded tent vanishing at both ends of the window. -/
private noncomputable def speed (ε t : ℝ) : ℝ :=
  2 * (Real.sqrt (1 + ε ^ 2) - Real.sqrt (t ^ 2 + ε ^ 2))

/-- A plus-polarized wave with the chosen strain rate. -/
private noncomputable def pulse (ε : ℝ) : PlaneWave :=
  ⟨1, 0, fun t => ∫ u in 0..t, speed ε u⟩

variable {ε : ℝ}

private lemma speed_smooth (h : 0 < ε) : ContDiff ℝ 1 (speed ε) := by
  have hs : ContDiff ℝ 1 (fun t : ℝ => t ^ 2 + ε ^ 2) :=
    (contDiff_id.pow 2).add contDiff_const
  exact contDiff_const.mul (contDiff_const.sub (hs.sqrt fun _ => by positivity))

private lemma pulse_deriv (h : 0 < ε) (t : ℝ) :
    HasDerivAt (pulse ε).profile (speed ε t) t := by
  have hc := (speed_smooth h).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private lemma pulse_smooth (h : 0 < ε) : ContDiff ℝ 2 (pulse ε).profile := by
  apply (contDiff_succ_iff_deriv (n := 1)).mpr
  refine ⟨fun t => (pulse_deriv h t).differentiableAt, by norm_num, ?_⟩
  rw [show deriv (pulse ε).profile = speed ε from funext fun t => (pulse_deriv h t).deriv]
  exact speed_smooth h

private lemma pulse_rate (h : 0 < ε) : deriv ((pulse ε).strain 0 0) = speed ε := by
  have he : (pulse ε).strain 0 0 = (pulse ε).profile := by
    funext t
    simp [strain_eq, polarization, pulse]
  rw [he]
  exact funext fun t => (pulse_deriv h t).deriv

private lemma pulse_tide (h : 0 < ε) (t : ℝ) : |(pulse ε).tide 0 0 t| ≤ 1 := by
  have hn : 0 < t ^ 2 + ε ^ 2 := by positivity
  have hd : HasDerivAt (speed ε) (-2 * (t / Real.sqrt (t ^ 2 + ε ^ 2))) t := by
    have ht := (((hasDerivAt_id' t).pow 2).add_const (ε ^ 2)).sqrt hn.ne'
    convert (ht.const_sub (Real.sqrt (1 + ε ^ 2))).const_mul 2 using 1
    · rfl
    · norm_num [Pi.pow_apply]
      ring
  have he := (pulse ε).strain_second 0 0 (pulse_smooth h) t
  rw [pulse_rate h, hd.deriv] at he
  have ht : (pulse ε).tide 0 0 t = -(t / Real.sqrt (t ^ 2 + ε ^ 2)) := by linarith
  rw [ht, abs_neg, abs_div, abs_of_pos (Real.sqrt_pos.mpr hn),
    div_le_iff₀ (Real.sqrt_pos.mpr hn), one_mul]
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [sq_abs, Real.sq_sqrt hn.le]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-!
## B. Displacement estimate
-/

private lemma speed_lower (h : 0 < ε) (t : ℝ) : 2 * (1 - ε - |t|) ≤ speed ε t := by
  have hl : 1 ≤ Real.sqrt (1 + ε ^ 2) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    nlinarith
  have hu : Real.sqrt (t ^ 2 + ε ^ 2) ≤ |t| + ε := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [sq_abs t, mul_nonneg (abs_nonneg t) h.le]⟩
  unfold speed
  linarith

private lemma linear_area (ε m a b : ℝ) :
    (∫ t in a..b, 2 * (1 - ε + m * t)) =
      (2 * (1 - ε) * b + m * b ^ 2) - (2 * (1 - ε) * a + m * a ^ 2) := by
  have hd (t : ℝ) : HasDerivAt (fun x => 2 * (1 - ε) * x + m * x ^ 2)
      (2 * (1 - ε + m * t)) t := by
    convert ((hasDerivAt_id' t).const_mul (2 * (1 - ε))).add
      (((hasDerivAt_id' t).pow 2).const_mul m) using 1
    norm_num
    ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)

private lemma pulse_displacement (h : 0 < ε) :
    2 - 4 * ε ≤ (pulse ε).strain 0 0 1 - (pulse ε).strain 0 0 (-1) := by
  have hc := (speed_smooth h).continuous
  have ha : (∫ t in (-1 : ℝ)..0, 2 * (1 - ε + 1 * t)) ≤ ∫ t in (-1 : ℝ)..0, speed ε t := by
    apply intervalIntegral.integral_mono_on (by norm_num) (Continuous.intervalIntegrable
      (by fun_prop) _ _) (hc.intervalIntegrable _ _)
    intro t ht
    simpa [abs_of_nonpos ht.2, sub_eq_add_neg] using speed_lower h t
  have hb : (∫ t in (0 : ℝ)..1, 2 * (1 - ε + -1 * t)) ≤ ∫ t in (0 : ℝ)..1, speed ε t := by
    apply intervalIntegral.integral_mono_on (by norm_num) (Continuous.intervalIntegrable
      (by fun_prop) _ _) (hc.intervalIntegrable _ _)
    intro t ht
    simpa [abs_of_nonneg ht.1, sub_eq_add_neg] using speed_lower h t
  rw [linear_area, intervalIntegral.integral_symm] at ha
  rw [linear_area] at hb
  simp only [strain_eq, polarization, pulse]
  norm_num
  linarith

/-!
## C. Sharpness
-/

/-- Every proposed coefficient below one half fails even on a fixed window of length
two with a global unit bound on the observed curvature. -/
lemma strain_change_sharp {C : ℝ} (h : C < 1 / 2) :
    ∃ W : PlaneWave, ContDiff ℝ 2 W.profile ∧ linearizedEinsteinVacuum W.perturbation ∧
      deriv (W.strain 0 0) (-1) = 0 ∧ deriv (W.strain 0 0) 1 = 0 ∧
      (∀ t, |W.tide 0 0 t| ≤ 1) ∧ C * (2 : ℝ) ^ 2 < |W.strain 0 0 1 - W.strain 0 0 (-1)| := by
  let ε := (1 / 2 - C) / 2
  have he : 0 < ε := by unfold ε; linarith
  refine ⟨pulse ε, pulse_smooth he, (pulse ε).vacuum (pulse_smooth he), ?_, ?_,
    pulse_tide he, ?_⟩
  · rw [pulse_rate he]
    norm_num [speed]
  · rw [pulse_rate he]
    norm_num [speed]
  · have hl : C * (2 : ℝ) ^ 2 < 2 - 4 * ε := by unfold ε; linarith
    exact (hl.trans_le (pulse_displacement he)).trans_le (le_abs_self _)

end GeneralRelativity.Metrics.Linearized.PlaneWave
