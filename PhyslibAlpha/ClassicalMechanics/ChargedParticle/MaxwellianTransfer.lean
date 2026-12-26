/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.BoronRadiation
public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.PublishedLawson
public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.RelativeVelocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!

# Transferring thermal certificates to cross sections

## i. Overview

A tabulated thermal fit and the integral of a supplied cross section are
different inputs. Quantify how close they need to be. For three fuels use
a uniform absolute error on normalized net heating. No differentiability,
matching optimal temperatures or uniqueness of the optimum is required.

For proton-boron fuel, test a different hypothesis. Given a reference cross
section whose heating is bounded above by the fit, any measured section
restoring balance in the excluded region must exceed 102 percent of the
reference on more than a null set. A change at isolated energies cannot do it.

## ii. Key results

- `thermal_transfer` transports a certified fit minimum to rigorous bounds.
- `tritium_transfer`, `deuterium_transfer` and `helium_transfer` specialize it.
- `boron_section_obstruction` gives the necessary cross-section discrepancy.

## iii. Table of contents

- A. Stability of an attained minimum
- B. Energy-integral applications
- C. Proton-boron obstruction

## iv. References

* S. Atzeni and J. Meyer-ter-Vehn, The Physics of Inertial Fusion,
  equations 1.45 to 1.50 and table 1.3. [ref: atzeni_2004_inertial_fusion]
* S. E. Wurzel and S. C. Hsu, Appendix D, equations D1 to D3.
  [ref: wurzel_hsu_lawson]
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.DirectConverter

open MeasureTheory Real Set

/-!

## A. Stability of an attained minimum

-/

/-- The lower endpoint excludes smaller products. The upper endpoint is feasible.
These two facts make sense even without a continuity hypothesis. -/
def ThermalBracket (Y : ℝ → ℝ) (K : Set ℝ) (a b : ℝ) : Prop :=
  a ∈ lowerBounds (thermalProducts Y K) ∧ b ∈ thermalProducts Y K

lemma thermal_transfer {F Y : ℝ → ℝ} {K : Set ℝ} {L U δ : ℝ}
    (hf : ∃ z ∈ Icc (1 / U) (1 / L), IsLeast (thermalProducts F K) z)
    (hu : 0 < U) (hd : 0 ≤ δ) (hl : δ < L)
    (he : ∀ T ∈ K, |Y T - F T| ≤ δ) :
    ThermalBracket Y K (1 / (U + δ)) (1 / (L - δ)) := by
  obtain ⟨z, ⟨ha, hb⟩, ⟨hz, t, ht, hm⟩, hmin⟩ := hf
  constructor
  · rintro w ⟨hw, T, hT, hw'⟩
    have h : F T ≤ U := by
      by_contra! h
      have hp := hu.trans h
      have hk : 1 / F T ∈ thermalProducts F K :=
        ⟨by positivity, T, hT, (div_mul_cancel₀ (1 : ℝ) hp.ne').ge⟩
      exact (one_div_lt_one_div_of_lt hu h).not_ge (ha.trans (hmin hk))
    have hy : Y T ≤ U + δ := by linarith only [h, (abs_le.mp (he T hT)).2]
    exact (div_le_iff₀ (by positivity)).mpr (hw'.trans (mul_le_mul_of_nonneg_left hy hw.le))
  · have hl' := hd.trans_lt hl
    have hz' := (le_div_iff₀ hl').mp hb
    have hf' : L ≤ F t := le_of_mul_le_mul_left (hz'.trans hm) hz
    have hy : L - δ ≤ Y t := by linarith only [hf', (abs_le.mp (he t ht)).1]
    have hp := sub_pos.mpr hl
    refine ⟨by positivity, t, ht, ?_⟩
    exact (div_mul_cancel₀ (1 : ℝ) hp.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left hy (by positivity))

/-!

## B. Energy-integral applications

-/

/-- Maxwellian net heating for a weighted section in consistent scaled units.
Absorb the relative speed coefficient, charged energy, pair counting and
heat capacity into σ. For D-D sum both weighted sections before averaging.
The remaining term subtracts radiation once. -/
def sectionNet (σ : ℝ → ℝ) (ρ T : ℝ) : ℝ :=
  maxwellRate 1 σ T / T - ρ / √T

/-- Require an integrable collision observable and an explicit calibration
error on the normalized rate throughout the temperature interval. -/
def SectionCalibration (σ : ℝ → ℝ) (ρ : ℝ) (F : ℝ → ℝ) (K : Set ℝ) (δ : ℝ) : Prop :=
  ∀ T ∈ K, IntegrableOn (fun E => σ E * (1 * √E) * relativeDensity T E) (Ioi 0) ∧
    |sectionNet σ ρ T - F T| ≤ δ

lemma tritium_transfer {σ : ℝ → ℝ} {δ : ℝ} (hd : 0 ≤ δ) (hl : δ < 0.637)
    (he : SectionCalibration σ 0.1111 (fitNet tritiumFit 111100) (Icc 0.2 100) δ) :
    ThermalBracket (sectionNet σ 0.1111) (Icc 0.2 100)
      (1 / (0.644 + δ)) (1 / (0.637 - δ)) :=
  thermal_transfer tritium_minimum (by norm_num) hd hl (fun T ht => (he T ht).2)

lemma deuterium_transfer {σ : ℝ → ℝ} {δ : ℝ} (hd : 0 ≤ δ) (hl : δ < 0.00765)
    (he : SectionCalibration σ 0.1111 deuteriumNet (Icc 0.2 100) δ) :
    ThermalBracket (sectionNet σ 0.1111) (Icc 0.2 100)
      (1 / (0.00771 + δ)) (1 / (0.00765 - δ)) :=
  thermal_transfer deuterium_minimum (by norm_num) hd hl (fun T ht => (he T ht).2)

lemma helium_transfer {σ : ℝ → ℝ} {δ : ℝ} (hd : 0 ≤ δ) (hl : δ < 0.177)
    (he : SectionCalibration σ 0.3333 (fitNet heliumFit 333300) (Icc 0.5 190) δ) :
    ThermalBracket (sectionNet σ 0.3333) (Icc 0.5 190)
      (1 / (0.179 + δ)) (1 / (0.177 - δ)) :=
  thermal_transfer helium_minimum (by norm_num) hd hl (fun T ht => (he T ht).2)

/-!

## C. Proton-boron obstruction

-/

lemma maxwell_rate_domination {σ τ : ℝ → ℝ} {v T c : ℝ} (hv : 0 < v) (ht : 0 < T)
    (hi : IntegrableOn (fun E => σ E * (v * √E) * relativeDensity T E) (Ioi 0))
    (hj : IntegrableOn (fun E => τ E * (v * √E) * relativeDensity T E) (Ioi 0))
    (he : ∀ᵐ E ∂volume.restrict (Ioi 0), σ E ≤ c * τ E) :
    maxwellRate v σ T ≤ c * maxwellRate v τ T := by
  rw [maxwellRate, maxwellRate, ← integral_const_mul]
  refine integral_mono_ae hi (Integrable.const_mul hj c) (he.mono ?_)
  intro E hE
  have hd : 0 ≤ relativeDensity T E := by unfold relativeDensity; positivity
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE
    (show 0 ≤ v * √E by positivity)) hd
  simpa only [mul_assoc] using h

/-- A null-set exception to a two-percent cross-section bound cannot explain
balance. Use unweighted sections here, with v the speed coefficient and rates
in units of 10⁻²⁰ m³/s. The reference calibration is an explicit hypothesis. -/
lemma boron_section_obstruction {σ τ : ℝ → ℝ} {v T Te r : ℝ}
    (ht : T ∈ boronRange) (he : 0.6 * T ≤ Te) (hh : Te ≤ 511)
    (hr : 0 < r) (hv : 0 < v)
    (hi : IntegrableOn (fun E => σ E * (v * √E) * relativeDensity T E) (Ioi 0))
    (hj : IntegrableOn (fun E => τ E * (v * √E) * relativeDensity T E) (Ioi 0))
    (href : 8680 * maxwellRate v τ T / √T ≤ boronHeating T)
    (hbal : boronRadiation T Te r ≤ r * (8680 * maxwellRate v σ T / √T)) :
    ¬(∀ᵐ E ∂volume.restrict (Ioi 0), σ E ≤ 1.02 * τ E) := by
  intro h
  have ht' : 0 < T := by linarith [ht.1]
  have hm := maxwell_rate_domination hv ht' hi hj h
  apply (not_lt.mpr hbal)
  apply boron_radiation_gap ht he hh hr
  rw [div_le_iff₀ (sqrt_pos.mpr ht')] at href ⊢
  linarith only [href, hm]

end ClassicalMechanics.DirectConverter
