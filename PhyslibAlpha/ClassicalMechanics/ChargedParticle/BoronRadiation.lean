/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.BoronBalance
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!

# Relativistic radiation and the proton-boron burn condition

## i. Overview

How much cooler must electrons be for charged products even to cover radiation?
Use the temperature correction in [ref: wurzel_hsu_lawson], Appendix D, D1 to D3.
As in the classical comparison, divide power density by squared boron density
and the square root of ion temperature, in the same scaled units. Here T and Te
are ion and electron temperatures in keV. We use 511 keV for the electron rest
energy and 0.3333 for the rounded radiation coefficient. The charge factors
are those of fully ionized fuel at proton to boron number ratio r.

The ion rate comes from [ref: atzeni_2004_inertial_fusion], table 1.3 and
equation 1.65, including the separate resonance. The two percent allowance on
heating is a hypothesis. The proof makes no assertion about experimental error.
The calculation uses the electron temperature in the optically thin radiation
formula. It does not model maintaining two temperatures, particle distributions
outside the thermal fit, or photon recapture.

## ii. Key results

- `boron_radiation_gap` rules out balance for every positive mixture when
  0.6 T ≤ Te ≤ 511 and 50 ≤ T ≤ 500, even before transport.
- `boron_cooling_necessary` applies this obstruction at every positive product.
- `boron_radiation_switch` exhibits the reversal at the classical witness.

## iii. Table of contents

- A. Low and intermediate temperature bounds
- B. Radiation lower bound
- C. Uniform exclusion

## iv. References

* Samuel E. Wurzel and Scott C. Hsu, Progress toward fusion energy breakeven
  and gain as measured against the Lawson criterion, Appendix D.
  [ref: wurzel_hsu_lawson]
* S. Atzeni and J. Meyer-ter-Vehn, The Physics of Inertial Fusion, page 19.
  [ref: atzeni_2004_inertial_fusion]
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.DirectConverter

open Real Set

/-!

## A. Low and intermediate temperature bounds

-/

/-- Upper enclosure from 50 to 150 keV for the smooth part of the fit. -/
def coolBoronCells : List FitCell :=
  [⟨648823, 12040014, 0⟩, ⟨778762, 11663364, 0⟩, ⟨890780, 11396306, 0⟩,
   ⟨987137, 11197849, 0⟩, ⟨1070191, 11045042, 0⟩, ⟨1142034, 10924166, 0⟩,
   ⟨1204430, 10826485, 0⟩, ⟨1258836, 10746211, 0⟩, ⟨1306451, 10679338, 0⟩,
   ⟨1348265, 10622991, 0⟩, ⟨1385096, 10575082, 0⟩, ⟨1417628, 10534014, 0⟩,
   ⟨1446432, 10498589, 0⟩, ⟨1471990, 10467859, 0⟩, ⟨1494713, 10441063, 0⟩,
   ⟨1500000, 10511086, 0⟩]

lemma cool_boron_cap {T : ℝ} (ht : T ∈ Icc (50 : ℝ) 150) :
    boronHeating T ≤ 13.62 := by
  have hc : checkCover boronFit 0 13500000 1500000 500000 coolBoronCells = true := by
    decide +kernel
  have hl : (500000 : ℝ) ≤ 10000 * T := by linarith [ht.1]
  have hu : 10000 * T ≤ (1500000 : ℝ) := by linarith [ht.2]
  have he := cover_sound _ hc (by intro h'; cases h') hl hu
  norm_num at he
  unfold boronHeating
  linarith [resonance_cap (by linarith [ht.1] : 0 < T)]

/-- Upper enclosure from 150 to 200 keV for the smooth part of the fit. -/
def warmBoronCells : List FitCell :=
  [⟨1548320, 10238112, 0⟩, ⟨1592316, 10189638, 0⟩, ⟨1632509, 10146723, 0⟩,
   ⟨1669339, 10108486, 0⟩, ⟨1703180, 10074224, 0⟩, ⟨1734354, 10043362, 0⟩,
   ⟨1763136, 10015449, 0⟩, ⟨1789767, 9990090, 0⟩, ⟨1814456, 9966972, 0⟩,
   ⟨1837385, 9945833, 0⟩, ⟨1858714, 9926446, 0⟩, ⟨1878586, 9908612, 0⟩,
   ⟨1897127, 9892170, 0⟩, ⟨1914448, 9876981, 0⟩, ⟨1930649, 9862918, 0⟩,
   ⟨1945820, 9849872, 0⟩, ⟨1960041, 9837752, 0⟩, ⟨1973385, 9826470, 0⟩,
   ⟨1985918, 9815953, 0⟩, ⟨1997699, 9806139, 0⟩, ⟨2000000, 9836893, 0⟩]

lemma warm_boron_cap {T : ℝ} (ht : T ∈ Icc (150 : ℝ) 200) :
    boronHeating T ≤ 16.62 := by
  have hc : checkCover boronFit 0 16500000 2000000 1500000 warmBoronCells = true := by
    decide +kernel
  have hl : (1500000 : ℝ) ≤ 10000 * T := by linarith [ht.1]
  have hu : 10000 * T ≤ (2000000 : ℝ) := by linarith [ht.2]
  have he := cover_sound _ hc (by intro h'; cases h') hl hu
  norm_num at he
  unfold boronHeating
  linarith [resonance_cap (by linarith [ht.1] : 0 < T)]

/-!

## B. Radiation lower bound

-/

/-- Electron-ion radiation factor multiplying the charge-squared sum. -/
def ionFactor (x : ℝ) : ℝ := 1 + 1.78 * x ^ (1.34 : ℝ)

/-- Electron-electron correction multiplying squared electron density. -/
def electronFactor (x : ℝ) : ℝ :=
  2.12 * x * (1 + 1.1 * x + x ^ 2 - 1.25 * x ^ (2.5 : ℝ))

/-- Normalized relativistically corrected bremsstrahlung power density. -/
def boronRadiation (T Te r : ℝ) : ℝ :=
  0.3333 * √(Te / T) * ((r + 5) * (r + 25) * ionFactor (Te / 511) +
    (r + 5) ^ 2 * electronFactor (Te / 511))

lemma radiation_factors {x u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v)
    (hs : v ^ 2 ≤ u) (hl : u ≤ x) (hh : x ≤ 1) :
    1 + 1.78 * (u * v) ≤ ionFactor x ∧ 2.12 * u ≤ electronFactor x := by
  have hx := hu.trans_le hl
  constructor
  · have hp := rpow_le_rpow_of_exponent_ge hx hh (by norm_num : (1.34 : ℝ) ≤ 1 + 1 / 2)
    rw [Real.rpow_add hx, Real.rpow_one, ← sqrt_eq_rpow] at hp
    have hs' := (le_sqrt hv hx.le).mpr (hs.trans hl)
    unfold ionFactor
    linarith only [(mul_le_mul hl hs' hv hx.le).trans hp]
  · have hp := rpow_le_rpow_of_exponent_ge hx hh (by norm_num : (2 : ℝ) ≤ 2.5)
    rw [Real.rpow_two] at hp
    have h : 1 ≤ 1 + 1.1 * x + x ^ 2 - 1.25 * x ^ (2.5 : ℝ) := by
      linarith only [hp, hx, mul_nonneg hx.le (sub_nonneg.mpr hh)]
    unfold electronFactor
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 2.12 * x by positivity), hl]

lemma boron_radiation_lower {T Te r u v : ℝ} (ht : 0 < T) (hr : 0 < r)
    (he : 0.6 * T ≤ Te) (hh : Te ≤ 511) (hu : 0 < u) (hv : 0 ≤ v)
    (hs : v ^ 2 ≤ u) (hl : u ≤ Te / 511) :
    0.3333 * 0.774 * ((r + 5) * (r + 25) * (1 + 1.78 * (u * v)) +
      (r + 5) ^ 2 * (2.12 * u)) ≤ boronRadiation T Te r := by
  obtain ⟨ha, hb⟩ := radiation_factors hu hv hs hl (by linarith)
  have ht' : 0 < Te := by linarith
  have h : 0.774 ≤ √(Te / T) := by
    rw [le_sqrt (by norm_num) (by positivity), le_div_iff₀ ht]
    linarith
  unfold boronRadiation
  refine mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num)) ?_ (by positivity) (by positivity)
  exact add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
    (mul_le_mul_of_nonneg_left hb (by positivity))

/-!

## C. Uniform exclusion

-/

/-- Even a two percent increase in fitted heating leaves a strict deficit
throughout this temperature region, uniformly over all positive compositions. -/
lemma boron_radiation_gap {T Te r q : ℝ} (ht : T ∈ boronRange)
    (he : 0.6 * T ≤ Te) (hh : Te ≤ 511) (hr : 0 < r) (hq : q ≤ 1.02 * boronHeating T) :
    r * q < boronRadiation T Te r := by
  have ht' : 0 < T := by linarith [ht.1]
  have hq' := mul_le_mul_of_nonneg_left hq hr.le
  have hd := sq_nonneg (r - 10)
  have hr' := sq_nonneg r
  rcases le_or_gt T 150 with hc | hc
  · have hb := mul_le_mul_of_nonneg_left (cool_boron_cap (T := T) ⟨ht.1, hc⟩) hr.le
    have hl := boron_radiation_lower ht' hr he hh (by norm_num : (0 : ℝ) < 0.058)
      (by norm_num : (0 : ℝ) ≤ 0.24) (by norm_num) (by linarith [ht.1])
    linarith only [hq', hr, hr', hd, hb, hl]
  rcases le_or_gt T 200 with hw | hw
  · have hb := mul_le_mul_of_nonneg_left (warm_boron_cap (T := T) ⟨hc.le, hw⟩) hr.le
    have hl := boron_radiation_lower ht' hr he hh (by norm_num : (0 : ℝ) < 0.176)
      (by norm_num : (0 : ℝ) ≤ 0.419) (by norm_num) (by linarith)
    linarith only [hq', hr, hr', hd, hb, hl]
  have hb := mul_le_mul_of_nonneg_left (boron_cap ht) hr.le
  have hl := boron_radiation_lower ht' hr he hh (by norm_num : (0 : ℝ) < 0.234)
    (by norm_num : (0 : ℝ) ≤ 0.483) (by norm_num) (by linarith)
  linarith only [hq', hr, hr', hd, hb, hl]

/-- Even non-strict balance requires cooler electrons. The extra loss L can
include transport or recirculating power in the scaled balance. -/
lemma boron_cooling_necessary {T Te r q z L : ℝ} (ht : T ∈ boronRange)
    (hh : Te ≤ 511) (hr : 0 < r) (hq : q ≤ 1.02 * boronHeating T)
    (hz : 0 < z) (hl : 0 ≤ L) (h : L ≤ z * (r * q - boronRadiation T Te r)) :
    Te < 0.6 * T := by
  by_contra! he
  exact (mul_neg_of_pos_of_neg hz (sub_neg.mpr
    (boron_radiation_gap ht he hh hr hq))).not_ge (hl.trans h)

/-- The classical witness reverses sign under the temperature correction,
even when the corrected comparison grants a larger heating budget. -/
lemma boron_radiation_switch :
    BoronBurn 0.3333 295 3400 11 ∧
      11 * (1.02 * boronHeating 295) < boronRadiation 295 295 11 :=
  ⟨boron_ratio_witness, boron_radiation_gap (by norm_num [boronRange])
    (by norm_num) (by norm_num) (by norm_num) le_rfl⟩

end ClassicalMechanics.DirectConverter
