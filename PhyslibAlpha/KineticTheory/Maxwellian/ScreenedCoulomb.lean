/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Transport integral for screened Coulomb scattering

The screened angular kernel has a finite transport moment with an exact logarithmic correction.

## i. Overview

Write s for the squared sine of the half scattering angle. After azimuthal
integration the solid angle element is 4π ds. The momentum transfer weight
is 2s. Keep the screening parameter positive and allow it to vary with speed.
For relative speed g, reduced mass μ and Coulomb coupling K, the differential
cross section is (K / (2 μ g²))² / (A + s)².

For independent Maxwellians with common drift, write D for the sum of
component variances and z = g²/(2D). Use the Maxwellian relative-energy law
2 √z exp(-z) / √π on the positive half-line. The mean transferred energy
at fixed speed and angle is written as 2s g² times a coefficient H. This
module takes H as an input. The resulting effective logarithm is an
exponential average, so no single representative speed is needed.

## ii. Key results

- `screened_transport` integrates the momentum transfer cross section.
- `screened_rate_eq` reduces the energy-weighted heat rate to a single logarithm.
- `effectiveLog_const` evaluates that logarithm for constant angular screening.

## iii. Table of contents

- A. Angular integral
- B. Thermal averaging

## iv. References

* Geant4 Collaboration, Physics Reference Manual, Single Scattering, Screened
  Coulomb Potential and NIEL, equations (72) to (75), for the angular law.
  [ref: geant4_screened_coulomb]
-/

@[expose] public noncomputable section

namespace KineticTheory

open Real MeasureTheory Set

/-!

## A. Angular integral

-/

/-- Screened differential cross section at squared half-angle sine s. -/
def screenedSection (K μ g A s : ℝ) : ℝ :=
  (K / (2 * μ * g ^ 2)) ^ 2 / (A + s) ^ 2

/-- Coulomb logarithm for the screened Rutherford transport cross section. -/
def transportLog (A : ℝ) : ℝ := (log ((A + 1) / A) - 1 / (A + 1)) / 2

lemma transportLog_pos {A : ℝ} (ha : 0 < A) : 0 < transportLog A := by
  have h := Real.log_lt_sub_one_of_pos (show 0 < A / (A + 1) by positivity)
    (by intro he; rw [div_eq_iff (by positivity)] at he; linarith)
  rw [Real.log_div ha.ne' (by positivity)] at h
  rw [transportLog, Real.log_div (by positivity) ha.ne']
  have he : A / (A + 1) + 1 / (A + 1) = 1 := by field_simp
  linarith

lemma screened_angular_integral {A : ℝ} (ha : 0 < A) :
    (∫ s in (0 : ℝ)..1, s / (A + s) ^ 2) = 2 * transportLog A := by
  let F (s : ℝ) := log (A + s) + A / (A + s)
  have hp : ∀ s ∈ uIcc (0 : ℝ) 1, 0 < A + s := by
    rw [uIcc_of_le zero_le_one]
    exact fun _ h => add_pos_of_pos_of_nonneg ha h.1
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt F (s / (A + s) ^ 2) s := by
    intro s hs
    have h := (hasDerivAt_id' s).const_add A
    have hn := (hp s hs).ne'
    convert (h.log hn).add ((hasDerivAt_const s A).div h hn) using 1
    field_simp
    ring
  have hi : IntervalIntegrable (fun s => s / (A + s) ^ 2) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_id.div (continuousOn_const.add continuousOn_id |>.pow 2)
      (fun s hs => pow_ne_zero _ (hp s hs).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, transportLog,
    Real.log_div (by positivity) ha.ne']
  unfold F
  rw [add_zero, div_self ha.ne']
  have he : A / (A + 1) + 1 / (A + 1) = 1 := by field_simp
  linarith

/-- Transport cross section including the azimuthal integral. -/
def screenedTransport (K μ g A : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, 4 * π * (2 * s) * screenedSection K μ g A s

lemma screened_transport (K μ g : ℝ) {A : ℝ} (ha : 0 < A) :
    screenedTransport K μ g A = 4 * π * K ^ 2 / (μ ^ 2 * g ^ 4) * transportLog A := by
  have he (s : ℝ) : 4 * π * (2 * s) * screenedSection K μ g A s =
      (8 * π * (K / (2 * μ * g ^ 2)) ^ 2) * (s / (A + s) ^ 2) := by
    unfold screenedSection
    ring
  unfold screenedTransport
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, screened_angular_integral ha]
  ring

/-!

## B. Thermal averaging

-/

/-- Average the transport logarithm at the relative speeds √(2Dz). -/
def effectiveLog (D : ℝ) (A : ℝ → ℝ) : ℝ :=
  ∫ z in Ioi (0 : ℝ), exp (-z) * transportLog (A (√(2 * D * z)))

lemma effectiveLog_const (D A : ℝ) : effectiveLog D (fun _ => A) = transportLog A := by
  rw [effectiveLog, integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]

/-- Maxwellian integral of relative speed times the energy transfer cross
section per pair. H multiplies the squared speed and the angular weight. -/
def screenedRate (K μ D H : ℝ) (A : ℝ → ℝ) : ℝ :=
  ∫ z in Ioi (0 : ℝ), (2 * √z * exp (-z) / √π) *
    (√(2 * D * z) * (H * (√(2 * D * z)) ^ 2) *
      screenedTransport K μ (√(2 * D * z)) (A (√(2 * D * z))))

/-- Use for integrable collision rates. No value of the cross section at
zero speed is needed. -/
lemma screened_rate_eq (K H : ℝ) {μ D : ℝ} (hm : 0 < μ) (hd : 0 < D)
    {A : ℝ → ℝ} (ha : ∀ g, 0 < g → 0 < A g) :
    screenedRate K μ D H A =
      8 * π * K ^ 2 * H / (√π * μ ^ 2 * √(2 * D)) * effectiveLog D A := by
  rw [screenedRate, effectiveLog, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z hz
  have hz' : 0 < z := hz
  dsimp only
  rw [screened_transport _ _ _ (ha _ (by positivity)), Real.sqrt_mul (by positivity : 0 ≤ 2 * D)]
  field_simp
  ring

end KineticTheory
