/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module


public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.FusionThresholds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Propagating cross-section errors to global Lawson products

An energy-dependent error bound controls every temperature at once.

## i. Overview

Absorb the speed conversion and charged heating weights into the cross sections
before comparing them. This allows one comparison for the sum of the two D-D
channels. A discrepancy bounded by δ times the square root of relative energy
changes the yield by at most 3δ/2 because mean relative energy is 3T/2.

For a sufficiently small error, this bounds the infimum of the ignition product
even if the optimum moves. Supplying a valid envelope over the entire positive
energy axis is a separate empirical obligation. A finite table of peaks alone
does not give one.

## ii. Key results

- `mean_relative_energy` evaluates the first moment of the Maxwell distribution.
- `heating_error` propagates the weighted cross-section error through the integral.
- `perturbed_lawson_bounds` encloses the global ignition product of another curve.

## iii. Table of contents

- A. Weighted cross sections
- B. Perturbation of the integral
- C. Global bounds

## iv. References

* Uses the Maxwellian normalization of `MaxwellianRate` and the channel weights
  of `FusionFuels`.
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.DirectConverter

open Real Set MeasureTheory

/-!

## A. Weighted cross sections

-/

/-- A cross section in heating units, incorporating speed and heat conversion. -/
def weightedSection (C : FusionChannel) (E : ℝ) : ℝ :=
  C.weight * C.speed * peakSection C.height C.center C.shape E

/-- Weighted cross section of the fuel, including both primary D-D branches. -/
def fuelSection : FusionFuel → ℝ → ℝ
  | .dt => weightedSection dtChannel
  | .dd => weightedSection ddProton + weightedSection ddNeutron
  | .dHe => weightedSection dHeChannel
  | .pB => weightedSection pBChannel

variable {T δ : ℝ} (F : FusionFuel)

lemma weighted_rate (C : FusionChannel) (T : ℝ) :
    maxwellRate 1 (weightedSection C) T = channelHeating C T := by
  rw [channelHeating, maxwellRate, maxwellRate, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro E _
  dsimp only [weightedSection]
  ring

lemma weighted_integrable (C : FusionChannel) (ht : 0 < T) :
    IntegrableOn (fun E => weightedSection C E * (1 * √E) * relativeDensity T E) (Ioi 0) := by
  by_contra h
  have he : maxwellRate 1 (weightedSection C) T = 0 := integral_undef h
  rw [weighted_rate, channel_heating_eq C ht] at he
  exact (mul_pos ht (channel_yield_pos C ht)).ne' he

lemma fuel_section_rate (ht : 0 < T) :
    maxwellRate 1 (fuelSection F) T = fuelHeating F T := by
  cases F
  · exact weighted_rate _ _
  · simp only [fuelSection, fuelHeating]
    rw [← weighted_rate, ← weighted_rate,
      maxwellRate, maxwellRate, maxwellRate, ← integral_add
        (weighted_integrable ddProton ht) (weighted_integrable ddNeutron ht)]
    simp only [Pi.add_apply, add_mul]
  · exact weighted_rate _ _
  · exact weighted_rate _ _

/-!

## B. Perturbation of the integral

-/

lemma mean_relative_energy (ht : 0 < T) :
    ∫ E in Ioi (0 : ℝ), E * relativeDensity T E = 3 / 2 * T := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2 + 1 + 1) (r := 1 / T)
    (by norm_num) (by positivity)
  rw [add_sub_cancel_right, one_div_one_div, rpow_add ht, rpow_add ht, rpow_one,
    Gamma_add_one (by norm_num), Gamma_add_one (by norm_num), Gamma_one_half_eq,
    ← sqrt_eq_rpow] at h
  calc
    _ = 2 / (√π * T * √T) * ∫ E in Ioi (0 : ℝ),
        E ^ ((1 : ℝ) / 2 + 1) * exp (-(1 / T * E)) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro E he
      dsimp only [relativeDensity]
      rw [rpow_add (show 0 < E from he), ← sqrt_eq_rpow, rpow_one]
      ring
    _ = _ := by rw [h]; field_simp; ring

/-- Uniform control of heating error, linear in temperature. -/
lemma heating_error {σ : ℝ → ℝ} (ht : 0 < T)
    (hi : IntegrableOn (fun E => σ E * (1 * √E) * relativeDensity T E) (Ioi 0))
    (he : ∀ E : ℝ, 0 < E → |σ E - fuelSection F E| ≤ δ * √E) :
    |maxwellRate 1 σ T - fuelHeating F T| ≤ δ * (3 / 2 * T) := by
  have hf : IntegrableOn
      (fun E => fuelSection F E * (1 * √E) * relativeDensity T E) (Ioi 0) := by
    by_contra h
    have hz : maxwellRate 1 (fuelSection F) T = 0 := integral_undef h
    rw [fuel_section_rate F ht, fuel_heating_eq F ht] at hz
    exact (mul_pos ht (fuel_yield_pos F ht)).ne' hz
  have hm : IntegrableOn (fun E => E * relativeDensity T E) (Ioi 0) := by
    by_contra h
    exact (show (0 : ℝ) < 3 / 2 * T by positivity).ne'
      ((mean_relative_energy ht).symm.trans (integral_undef h))
  rw [← fuel_section_rate F ht, maxwellRate, maxwellRate, ← integral_sub hi hf,
    ← mean_relative_energy ht, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (setIntegral_mono_on (Integrable.abs (Integrable.sub hi hf)) (Integrable.const_mul hm δ)
      measurableSet_Ioi ?_)
  intro E hE
  have hE' : 0 < E := hE
  have hd : 0 ≤ relativeDensity T E := by unfold relativeDensity; positivity
  rw [← sub_mul, ← sub_mul, one_mul, abs_mul, abs_mul, abs_of_nonneg hd,
    abs_of_nonneg (sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (he E hE')
    (sqrt_nonneg E)) hd).trans_eq ?_
  rw [mul_assoc δ, mul_self_sqrt hE'.le, mul_assoc]

/-!

## C. Global bounds

-/

/-- Products at temperatures with strictly positive heating. -/
def ignitionProducts (σ : ℝ → ℝ) : Set ℝ :=
  {z | ∃ T : ℝ, 0 < T ∧ 0 < maxwellRate 1 σ T ∧ z = T / maxwellRate 1 σ T}

/-- The optimum can move freely. The nominal maximizing temperature still
witnesses the upper bound, while the lower bound holds at every temperature. -/
lemma perturbed_lawson_bounds {σ : ℝ → ℝ}
    (hi : ∀ T : ℝ, 0 < T →
      IntegrableOn (fun E => σ E * (1 * √E) * relativeDensity T E) (Ioi 0))
    (he : ∀ E : ℝ, 0 < E → |σ E - fuelSection F E| ≤ δ * √E)
    (hd : 0 ≤ δ) (hs : 3 / 2 * δ < fuelYield F (fuelTemperature F)) :
    (ignitionProducts σ).Nonempty ∧ sInf (ignitionProducts σ) ∈
      Icc (1 / (fuelYield F (fuelTemperature F) + 3 / 2 * δ))
        (1 / (fuelYield F (fuelTemperature F) - 3 / 2 * δ)) := by
  have ht := fuel_temperature_pos F
  have hp := sub_pos.mpr hs
  have hw := (abs_sub_le_iff.mp (heating_error F ht (hi _ ht) he)).2
  rw [fuel_heating_eq F ht] at hw
  have hl : fuelTemperature F * (fuelYield F (fuelTemperature F) - 3 / 2 * δ) ≤
      maxwellRate 1 σ (fuelTemperature F) := by linarith
  have hm := (mul_pos ht hp).trans_le hl
  have hx : fuelTemperature F / maxwellRate 1 σ (fuelTemperature F) ∈ ignitionProducts σ :=
    ⟨_, ht, hm, rfl⟩
  have hb : 1 / (fuelYield F (fuelTemperature F) + 3 / 2 * δ) ∈
      lowerBounds (ignitionProducts σ) := by
    rintro z ⟨T, hT, hz, rfl⟩
    have hu := (abs_sub_le_iff.mp (heating_error F hT (hi T hT) he)).1
    rw [fuel_heating_eq F hT] at hu
    rw [div_le_div_iff₀ (by linarith) hz]
    linarith [mul_le_mul_of_nonneg_left (fuel_optimal F hT) hT.le]
  refine ⟨⟨_, hx⟩, le_csInf ⟨_, hx⟩ (fun _ hz => hb hz), (csInf_le ⟨_, hb⟩ hx).trans ?_⟩
  rw [div_le_div_iff₀ hm hp, one_mul]
  exact hl

end ClassicalMechanics.DirectConverter
