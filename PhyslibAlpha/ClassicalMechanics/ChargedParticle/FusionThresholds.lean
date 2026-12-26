/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module


public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.FusionFuels
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Global ignition products for four Maxwellian peak models

Rational intervals enclose the exact minimum over all positive temperatures.

## i. Overview

Use the cross sections, charged energies and units specified in `FusionFuels`.
The loss term is stored thermal energy divided by confinement time. The minimum
total ion density times confinement time equates this loss to Maxwellian heating
at an optimal temperature. Radiation, dilution, auxiliary heating and secondary
burn are excluded. These intervals certify evaluation of the stated model only.
They give no uncertainty estimate for experimental data or cross-section fits.

## ii. Key results

- `fuel_minimum` minimizes the ratio defined using the original integrals.
- `fuel_enclosure` gives rational bounds in units of 10²⁰ s/m³.

## iii. Table of contents

- A. Global minimum
- B. Rational bounds
- C. Four certificates

## iv. References

* [ref: atzeni_2004_inertial_fusion] Tables 1.1 and 1.2 for the inputs in `FusionFuels`.
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.DirectConverter

open Real Set

/-!

## A. Global minimum

-/

/-- Primary fuel choices with the mixture conventions in `FusionFuels`. -/
inductive FusionFuel
  | dt
  | dd
  | dHe
  | pB

/-- Temperature increase per unit time and ion density from charged products. -/
def fuelHeating : FusionFuel → ℝ → ℝ
  | .dt => channelHeating dtChannel
  | .dd => fun T => channelHeating ddProton T + channelHeating ddNeutron T
  | .dHe => channelHeating dHeChannel
  | .pB => channelHeating pBChannel

/-- Specific heating per unit temperature and ion density. -/
def fuelYield : FusionFuel → ℝ → ℝ
  | .dt => channelYield dtChannel
  | .dd => ddYield
  | .dHe => channelYield dHeChannel
  | .pB => channelYield pBChannel

/-- Optimum in keV, using the unique root for the paired primary channels. -/
def fuelTemperature : FusionFuel → ℝ
  | .dt => 64 / 3
  | .dd => dd_optimal.exists.choose
  | .dHe => 650 / 7
  | .pB => 1870 / 9

variable (F : FusionFuel)

/-- Optimal product in units of 10²⁰ s/m³. -/
def fuelThreshold : ℝ := 1 / fuelYield F (fuelTemperature F)

lemma fuel_heating_eq {T : ℝ} (ht : 0 < T) :
    fuelHeating F T = T * fuelYield F T := by
  cases F <;> simp only [fuelHeating, fuelYield, ddYield, channel_heating_eq _ ht, mul_add]

lemma fuel_yield_pos {T : ℝ} (ht : 0 < T) : 0 < fuelYield F T := by
  cases F
  · exact channel_yield_pos _ ht
  · exact add_pos (channel_yield_pos _ ht) (channel_yield_pos _ ht)
  · exact channel_yield_pos _ ht
  · exact channel_yield_pos _ ht

lemma fuel_temperature_pos : 0 < fuelTemperature F := by
  cases F <;> norm_num [fuelTemperature]
  exact dd_optimal.exists.choose_spec.1

lemma fuel_optimal {T : ℝ} (ht : 0 < T) :
    fuelYield F T ≤ fuelYield F (fuelTemperature F) := by
  cases F
  · rw [fuelYield, fuelTemperature, show 64 / 3 = burnOptimum dtChannel by
      norm_num [burnOptimum, dtChannel]]
    exact channel_optimal _ ht
  · exact dd_optimal.exists.choose_spec.2 ht
  · rw [fuelYield, fuelTemperature, show 650 / 7 = burnOptimum dHeChannel by
      norm_num [burnOptimum, dHeChannel]]
    exact channel_optimal _ ht
  · rw [fuelYield, fuelTemperature, show 1870 / 9 = burnOptimum pBChannel by
      norm_num [burnOptimum, pBChannel]]
    exact channel_optimal _ ht

lemma fuel_product_eq {T : ℝ} (ht : 0 < T) :
    T / fuelHeating F T = 1 / fuelYield F T := by
  rw [fuel_heating_eq F ht]
  field_simp

/-- The optimal product is attained and no positive temperature does better. -/
lemma fuel_minimum :
    IsLeast ((fun T => T / fuelHeating F T) '' Ioi 0) (fuelThreshold F) := by
  refine ⟨⟨_, fuel_temperature_pos F, fuel_product_eq F (fuel_temperature_pos F)⟩, ?_⟩
  rintro _ ⟨T, ht, rfl⟩
  dsimp only
  rw [fuel_product_eq F ht]
  exact one_div_le_one_div_of_le (fuel_yield_pos F ht) (fuel_optimal F ht)

/-!

## B. Rational bounds

-/

/-- Rational part of the channel yield when the temperature and inputs are rational. -/
def yieldFactor (C : FusionChannel) (T : ℝ) : ℝ :=
  C.weight * 2 * 0.004393 * C.height * (C.shape + 1).factorial *
    (T / C.center) ^ C.shape / (1 + C.shape / C.center * T) ^ (C.shape + 2)

lemma channel_factor (C : FusionChannel) (T : ℝ) {m : ℝ} (hm : 0 < m)
    (hs : C.speed = rateScale m) :
    channelYield C T = yieldFactor C T * exp 1 ^ C.shape / √(π * m * T) := by
  have := C.center_pos
  rw [channelYield, peakYield, hs, rateScale, yieldFactor, sqrt_mul (by positivity),
    sqrt_mul pi_pos.le, div_pow, div_pow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

lemma factor_bounds {k m T l u : ℝ} {p : ℕ} (hk : 0 < k) (hm : 0 < m) (ht : 0 < T)
    (hl : 0 < l) (hu : 0 < u)
    (ha : l ^ 2 * (3.141593 * m * T) < (k * 2.7182818283 ^ p) ^ 2)
    (hb : (k * 2.7182818286 ^ p) ^ 2 < u ^ 2 * (3.141592 * m * T)) :
    k * exp 1 ^ p / √(π * m * T) ∈ Ioo l u := by
  have hd : 0 < √(π * m * T) := by positivity
  constructor
  · rw [lt_div_iff₀ hd, ← sq_lt_sq₀ (by positivity) (by positivity), mul_pow l,
      sq_sqrt (by positivity)]
    refine lt_of_le_of_lt ?_ (ha.trans_le ?_)
    · have := pi_lt_d6.le
      gcongr
    · have := exp_one_gt_d9.le
      gcongr
  · rw [div_lt_iff₀ hd, ← sq_lt_sq₀ (by positivity) (by positivity), mul_pow u,
      sq_sqrt (by positivity)]
    refine lt_of_le_of_lt ?_ (hb.trans_le ?_)
    · have := exp_one_lt_d9.le
      gcongr
    · have := pi_gt_d6.le
      gcongr

/-!

## C. Four certificates

-/

lemma dt_yield : channelYield dtChannel (64 / 3) ∈ Ioo (0.7971389 : ℝ) 0.7971391 := by
  rw [channel_factor _ _ (by norm_num : (0 : ℝ) < 6 / 5) rfl]
  apply factor_bounds <;> norm_num [yieldFactor, dtChannel, Nat.factorial]

lemma helium_yield :
    channelYield dHeChannel (650 / 7) ∈ Ioo (0.21952896 : ℝ) 0.219529 := by
  rw [channel_factor _ _ (by norm_num : (0 : ℝ) < 6 / 5) rfl]
  apply factor_bounds <;> norm_num [yieldFactor, dHeChannel, Nat.factorial]

lemma boron_yield :
    channelYield pBChannel (1870 / 9) ∈ Ioo (0.06002916 : ℝ) 0.06002918 := by
  rw [channel_factor _ _ (by norm_num : (0 : ℝ) < 11 / 12) rfl]
  apply factor_bounds <;> norm_num [yieldFactor, pBChannel, Nat.factorial]

lemma proton_left_yield :
    channelYield ddProton (262.69782) ∈ Ioo (0.012744822 : ℝ) 0.012744825 := by
  rw [channel_factor _ _ (by norm_num : (0 : ℝ) < 1) rfl]
  apply factor_bounds <;> norm_num [yieldFactor, ddProton, Nat.factorial]

lemma neutron_left_yield :
    channelYield ddNeutron (262.69782) ∈ Ioo (0.002466406 : ℝ) 0.002466407 := by
  rw [channel_factor _ _ (by norm_num : (0 : ℝ) < 1) rfl]
  apply factor_bounds <;> norm_num [yieldFactor, ddNeutron, Nat.factorial]

lemma neutron_right_yield :
    channelYield ddNeutron (262.69784) ∈ Ioo (0.002466406 : ℝ) 0.002466407 := by
  rw [channel_factor _ _ (by norm_num : (0 : ℝ) < 1) rfl]
  apply factor_bounds <;> norm_num [yieldFactor, ddNeutron, Nat.factorial]

lemma dd_yield_bounds :
    ddYield (fuelTemperature .dd) ∈ Ioo (0.015211228 : ℝ) 0.015211232 := by
  let T := fuelTemperature .dd
  have ht : 0 < T := fuel_temperature_pos _
  have hi : T ∈ Ioo (262.69782 : ℝ) 262.69784 :=
    dd_bracket ht dd_optimal.exists.choose_spec.2
  have hp := channel_improves ddProton (by norm_num : (0 : ℝ) < 262.69782) ht hi.1.ne'
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hi.1.le)
      (by norm_num [burnOptimum, ddProton]))
  have hn := channel_improves ddNeutron (by norm_num : (0 : ℝ) < 262.69784) ht hi.2.ne
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi.2.le)
      (by norm_num [burnOptimum, ddNeutron]))
  have hl : ddYield 262.69782 ≤ ddYield T := dd_optimal.exists.choose_spec.2 (by norm_num)
  change ddYield T ∈ _
  constructor
  · apply lt_of_lt_of_le _ hl
    unfold ddYield
    linarith only [proton_left_yield.1, neutron_left_yield.1]
  · unfold ddYield
    linarith only [hp, hn, proton_left_yield.2, neutron_right_yield.2]

/-- Certified endpoints for the ideal ignition product. -/
def fuelInterval : FusionFuel → Set ℝ
  | .dt => Ioo 1.254486 1.254487
  | .dd => Ioo 65.74089 65.74092
  | .dHe => Ioo 4.555206 4.555208
  | .pB => Ioo 16.65856 16.65858

lemma reciprocal_bounds {x l u a b : ℝ} (hx : x ∈ Ioo l u) (hl : 0 < l)
    (ha : a < 1 / u) (hb : 1 / l < b) : 1 / x ∈ Ioo a b :=
  ⟨ha.trans (one_div_lt_one_div_of_lt (hl.trans hx.1) hx.2),
    (one_div_lt_one_div_of_lt hl hx.1).trans hb⟩

/-- Numerical enclosures of the four global thresholds, in units of 10²⁰ s/m³. -/
lemma fuel_enclosure : fuelThreshold F ∈ fuelInterval F := by
  cases F <;> rw [fuelThreshold, fuelInterval]
  · exact reciprocal_bounds dt_yield (by norm_num) (by norm_num) (by norm_num)
  · exact reciprocal_bounds dd_yield_bounds (by norm_num) (by norm_num) (by norm_num)
  · exact reciprocal_bounds helium_yield (by norm_num) (by norm_num) (by norm_num)
  · exact reciprocal_bounds boron_yield (by norm_num) (by norm_num) (by norm_num)

end ClassicalMechanics.DirectConverter
