/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhyslibAlpha.Relativity.General.Metrics.Linearized.PlaneWaveCurvature

/-!
# Finite-time tidal integrals for a plane gravitational wave

Two moments of the observed curvature recover the changes in strain and strain rate.

## i. Overview

Evaluate the metric perturbation and the mixed curvature along the time axis.
With the library's raised-index convention the measured curvature is half the
second strain derivative. The first moment about the final time recovers the
strain change after subtracting the drift due to the initial strain rate.
No endpoint stationarity or asymptotic limit is assumed.

## ii. Key results

- `integral_tide` computes the integrated tidal curvature.
- `integral_weighted_tide` retains the initial-rate correction.
- `memory_of_rest` specializes to vanishing initial and final strain rates.

## iii. Table of contents

- A. Observations along the time axis
- B. Finite-time identities

## iv. References

* Direct calculation for the plane waves defined in `Linearized.PlaneWave`.
-/

@[expose] public section

namespace GeneralRelativity.Metrics.Linearized.PlaneWave

open scoped SpaceTime

local notation "τ" => (Sum.inl 0 : Fin 1 ⊕ Fin 3)
local notation "sp" => (Sum.inr : Fin 3 → Fin 1 ⊕ Fin 3)

variable (W : PlaneWave) (i j : Fin 3)

/-!
## A. Observations along the time axis
-/

/-- Spatial metric component on the time axis in transverse-traceless coordinates. -/
noncomputable def strain (t : ℝ) : ℝ :=
  W.perturbation.hComp (t • Lorentz.Vector.basis τ) (sp j) (sp i)

/-- Mixed tidal curvature on the same worldline. -/
noncomputable def tide (t : ℝ) : ℝ :=
  linearizedRiemann W.perturbation (t • Lorentz.Vector.basis τ) (sp i) τ (sp j) τ

lemma strain_eq (t : ℝ) : W.strain i j t = W.polarization (sp j) (sp i) * W.profile t := by
  simp [strain, hComp_eq, phase, Lorentz.Vector.basis_apply]

lemma strain_contDiff (h : ContDiff ℝ 2 W.profile) : ContDiff ℝ 2 (W.strain i j) := by
  simp only [show W.strain i j = fun t => W.polarization (sp j) (sp i) * W.profile t from
    funext (strain_eq W i j)]
  exact contDiff_const.mul h

/-- The second time derivative of the strain is twice the mixed tidal curvature. -/
lemma strain_second (h : ContDiff ℝ 2 W.profile) (t : ℝ) :
    deriv (deriv (W.strain i j)) t = 2 * W.tide i j t := by
  have hd : ContDiff ℝ 1 (deriv W.profile) := h.deriv'
  have hs (u : ℝ) : deriv (W.strain i j) u = W.polarization (sp j) (sp i) * deriv W.profile u := by
    rw [show W.strain i j = fun t => W.polarization (sp j) (sp i) * W.profile t from
      funext (strain_eq W i j)]
    exact ((h.differentiable (by norm_num) u).hasDerivAt.const_mul _).deriv
  rw [funext hs, ((hd.differentiable (by norm_num) t).hasDerivAt.const_mul
    (W.polarization (sp j) (sp i))).deriv]
  simp [tide, tidal_eq W h, Lorentz.Vector.basis_apply]
  ring

/-!
## B. Finite-time identities
-/

private lemma tide_continuous (h : ContDiff ℝ 2 W.profile) : Continuous (W.tide i j) := by
  have hd : ContDiff ℝ 1 (deriv (W.strain i j)) := (W.strain_contDiff i j h).deriv'
  have he : W.tide i j = fun t => deriv (deriv (W.strain i j)) t / 2 := by
    funext t
    rw [strain_second W i j h]
    ring
  rw [he]
  exact (hd.continuous_deriv (by norm_num)).div_const _

private lemma rate_deriv (h : ContDiff ℝ 2 W.profile) (t : ℝ) :
    HasDerivAt (deriv (W.strain i j)) (2 * W.tide i j t) t := by
  have hd : ContDiff ℝ 1 (deriv (W.strain i j)) := (W.strain_contDiff i j h).deriv'
  rw [← strain_second W i j h]
  exact (hd.differentiable (by norm_num) t).hasDerivAt

/-- The zeroth tidal moment determines the change of strain rate. -/
lemma integral_tide (h : ContDiff ℝ 2 W.profile) (a b : ℝ) :
    2 * (∫ t in a..b, W.tide i j t) = deriv (W.strain i j) b - deriv (W.strain i j) a := by
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => W.rate_deriv i j h t)
    (continuous_const.mul (W.tide_continuous i j h) |>.intervalIntegrable _ _)

/-- A weighted curvature integral recovers strain change modulo initial drift. -/
lemma integral_weighted_tide (h : ContDiff ℝ 2 W.profile) (a b : ℝ) :
    2 * (∫ t in a..b, (b - t) * W.tide i j t) =
      W.strain i j b - W.strain i j a - (b - a) * deriv (W.strain i j) a := by
  let F := fun t => W.strain i j t + (b - t) * deriv (W.strain i j) t
  have hd (t : ℝ) : HasDerivAt F (2 * ((b - t) * W.tide i j t)) t := by
    have hs := ((W.strain_contDiff i j h).differentiable (by norm_num) t).hasDerivAt
    convert hs.add (((hasDerivAt_id' t).const_sub b).mul (W.rate_deriv i j h t)) using 1
    ring
  have hc : Continuous (fun t => 2 * ((b - t) * W.tide i j t)) :=
    continuous_const.mul ((continuous_const.sub continuous_id).mul (W.tide_continuous i j h))
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (hc.intervalIntegrable _ _)]
  unfold F
  ring

/-- A burst at rest at both endpoints has zero integrated tide but can retain strain. -/
lemma memory_of_rest (h : ContDiff ℝ 2 W.profile) {a b : ℝ}
    (ha : deriv (W.strain i j) a = 0) (hb : deriv (W.strain i j) b = 0) :
    (∫ t in a..b, W.tide i j t) = 0 ∧
      2 * (∫ t in a..b, (b - t) * W.tide i j t) = W.strain i j b - W.strain i j a := by
  constructor
  · linarith only [ha, hb, W.integral_tide i j h a b]
  · rw [integral_weighted_tide W i j h, ha, mul_zero, sub_zero]

end GeneralRelativity.Metrics.Linearized.PlaneWave
