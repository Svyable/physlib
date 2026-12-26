/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Linearized.SpinInterpolation
public import PhyslibAlpha.Relativity.General.Metrics.Linearized.VacuumSensing

/-!
# Sharp recovery for spatially decaying spin-two packets

Every ten-channel observation occurs in the decaying class.

## i. Overview

The spin frame identifies five complex coefficients with a complex symmetric
trace-free spatial block. Its real and imaginary parts are electric and magnetic.
All readings here refer to a single observation event. The envelope constant
may depend on the field.

## ii. Key results

- `localized_readings` realizes any ten-channel record.
- `localized_blind` proves sharpness against fewer than ten linear outputs.

## iii. Table of contents

- A. Conversion at an event
- B. Exact recovery and obstruction

## iv. References

* Direct derivation using the component conventions in the imported modules.
-/

@[expose] public section

namespace GeneralRelativity.Metrics.Linearized

open scoped SpaceTime

/-!
## A. Conversion at an event
-/

noncomputable section

open Complex

/-- Two diagonal contrasts and three shear components of the spinor in a Cartesian frame. -/
def spinContrasts (u : Fin 5 → ℂ) : Fin 5 → ℂ :=
  ![u 0 - 6 * u 2 + u 4, -u 0 - 6 * u 2 - u 4, I * (u 0 - u 4),
    2 * (u 3 - u 1), -2 * I * (u 1 + u 3)]

/-- Read off the electric and magnetic channels at the origin. -/
def spinObservation (F : SpinField) : VacuumReadings :=
  let v := spinContrasts (spinSlice F 0 0 0 0)
  (fun i => (v i).re, fun i => (v i).im)

/-- The inverse transformation from complex contrast data. -/
def spinCoefficients (z : Fin 5 → ℂ) : Fin 5 → ℂ :=
  ![(z 0 - z 1) / 4 - I * z 2 / 2, (-z 3 + I * z 4) / 4,
    -(z 0 + z 1) / 12, (z 3 + I * z 4) / 4, (z 0 - z 1) / 4 + I * z 2 / 2]

lemma spinContrasts_right (z : Fin 5 → ℂ) :
    spinContrasts (spinCoefficients z) = z := by
  funext i
  fin_cases i <;> apply Complex.ext <;>
    norm_num [spinContrasts, spinCoefficients, div_eq_mul_inv] <;> ring

lemma spinContrasts_left (u : Fin 5 → ℂ) :
    spinCoefficients (spinContrasts u) = u := by
  funext i
  fin_cases i <;> apply Complex.ext <;>
    norm_num [spinContrasts, spinCoefficients, div_eq_mul_inv] <;> ring

/-!
## B. Exact recovery and obstruction
-/

/-- Every record is realized by a decaying superposition of regular packets. -/
lemma localized_readings (y : VacuumReadings) :
    ∃ F, LocalizedSpin F ∧ spinObservation F = y := by
  let z : Fin 5 → ℂ := fun i => ⟨y.1 i, y.2 i⟩
  obtain ⟨h, he⟩ := spin_interpolation (spinCoefficients z)
  refine ⟨_, h, ?_⟩
  simp only [spinObservation, he, spinContrasts_right]
  rfl

/-- At a fixed event every vacuum tensor has a spatially decaying spinor representative. -/
lemma localized_frame {R : CurvatureArray} (h : VacuumFrame R) :
    ∃ F, LocalizedSpin F ∧ vacuumDecode (spinObservation F) = R := by
  obtain ⟨F, hf, he⟩ := localized_readings (vacuumRead R)
  exact ⟨F, hf, by rw [he, vacuumFrame_decode h]⟩

/-- Any instrument with fewer than ten scalar linear outputs has an invisible nonzero
curvature at the observation event even under uniform spatial decay. -/
lemma localized_blind {n : ℕ} (hn : n < 10) (L : CurvatureArray →ₗ[ℝ] (Fin n → ℝ)) :
    ∃ F, LocalizedSpin F ∧ vacuumDecode (spinObservation F) ≠ 0 ∧
      L (vacuumDecode (spinObservation F)) = 0 := by
  obtain ⟨P, hp, hv, R, hr, hl, he⟩ := exists_invisible_vacuum_curvature hn L
  have hf := vacuumFrame_linearized (hp 0) hv
  rw [he] at hf
  obtain ⟨F, hs, hu⟩ := localized_frame hf
  exact ⟨F, hs, by rw [hu]; exact hr, by rw [hu, hl]⟩

end

end GeneralRelativity.Metrics.Linearized
