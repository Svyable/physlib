/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module


public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.FusionThresholds
public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.GlobalLawson
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Fuel thresholds with direct conversion

A finite spectrum gives a sharp global export threshold when the current ceiling
allows full extraction at the optimum.

## i. Overview

Take unit normalized density and divide all powers by the thermal capacity.
Use the four integral heating functions in `FusionThresholds`. Confinement time
accounts for residual transport, with the spectrum treated separately as escape.
There is no independent generation, fixed load, stage cost or heat cycle.

A fraction r of direct output goes to recirculation, and heater efficiency is η.
The resulting loss per unit temperature is at least the escape slope times
1 - η (1 - r). Current saturation and radiation only increase this loss.
When radiation vanishes and the current limit suffices at the optimum, the
bound is sharp over all positive temperatures, counts and strict layouts.
It is an infimum for positive export, with no claim of dynamical stability.

## ii. Key results

- `fuel_export_strict` rules out export at or below the corrected bound.
- `fuel_export_isGLB` proves sharpness including the collector optimization.
- `ideal_export_enclosure` transfers all four intervals to strict export.

## iii. Table of contents

- A. Converter model
- B. Losses
- C. Export boundary

## iv. References

* Uses the finite-layout problem in `GlobalLawson` and the inputs of `FusionFuels`.
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.DirectConverter

open Set

/-!

## A. Converter model

-/

/-- Finite escaping spectrum with nonzero gain and a positive saturation drive. -/
structure FuelRecovery (ι : Type*) [Fintype ι] where
  /-- Stopping voltage in normalized units. -/
  U : ι → ℝ
  /-- Current per keV. -/
  I : ι → ℝ
  /-- Current ceiling in the same current units. -/
  J : ℝ
  /-- Heater efficiency. -/
  η : ℝ
  /-- Fraction of direct output recirculated outside the heater. -/
  r : ℝ
  voltage : ∀ i, 0 ≤ U i
  current : ∀ i, 0 ≤ I i
  gain : 0 < sourceGain U I
  drive : 0 < saturationDrive I J
  efficiency : η ∈ Ioc (0 : ℝ) 1
  draw : r ∈ Ico (0 : ℝ) 1

variable {ι : Type*} [Fintype ι] (R : FuelRecovery ι) (F : FusionFuel)

/-- Direct conversion with proportional recirculation. -/
def fuelPlant : Plant := ⟨0, 0, 0, 0, R.r⟩

/-- Normalized burn with square-root radiation coefficient ρ. -/
def fuelBurn (ρ : ℝ) : Burn := ⟨1, 1, ρ, 1, fuelHeating F, R.η⟩

/-- Residual heating per temperature after the best possible return. -/
def exportYield : ℝ :=
  fuelYield F (fuelTemperature F) - sourceGain R.U R.I * (1 - R.η * (1 - R.r))

/-- Feasible confinement products over all temperatures, counts and layouts. -/
def fuelProducts (ρ dt : ℝ) : Set ℝ :=
  globalProducts R.U R.I (fuelPlant R) R.J (fuelBurn R F ρ) 0 1 dt

lemma fuel_inputs (ρ : ℝ) {dt : ℝ} (hd : 0 < dt) :
    LawsonInputs R.U R.I (fuelPlant R) (fuelBurn R F ρ) 1 dt :=
  ⟨R.voltage, R.current, le_rfl, one_pos, one_pos, R.efficiency.1, hd⟩

/-!

## B. Losses

-/

variable {T ρ dt : ℝ}

/-- At zero stage cost a collector for each active level attains the envelope
in the inclusive relaxation. -/
lemma fuel_envelope (ht : 0 < T) :
    generationEnvelope R.U R.I (fuelPlant R) R.J T =
      (1 - R.r) * min T (saturationDrive R.I R.J) * sourceGain R.U R.I := by
  have hw : 0 < (1 - R.r) * min T (saturationDrive R.I R.J) :=
    mul_pos (sub_pos.mpr R.draw.2) (lt_min ht R.drive)
  have he (k : ℕ) : generationLimit R.U R.I (fuelPlant R) k R.J T =
      (1 - R.r) * min T (saturationDrive R.I R.J) * capacity R.U R.I k := by
    simp [generationLimit, bypass, demand, fuelPlant, recoveryWeight, margin, max_eq_right hw.le]
  apply le_antisymm
  · obtain ⟨k, _, hk⟩ := envelope_count R.U R.I (fuelPlant R) R.J T
    obtain ⟨s, _, hs⟩ := capacity_attained R.U R.I k
    rw [hk, he, hs]
    exact mul_le_mul_of_nonneg_left (layout_le_incident _ _ R.voltage R.current s) hw.le
  · have hcap : sourceGain R.U R.I = capacity R.U R.I (activeLevels R.U R.I).card :=
      sub_eq_zero.mp ((zero_loss_iff _ _ _ R.voltage R.current).mpr le_rfl)
    rw [hcap, ← he]
    exact generation_le_envelope _ _ _ _ R.voltage R.current le_rfl _ _

/-- Exact losses from temperature choice, radiation and current saturation. -/
lemma fuel_loss (ρ : ℝ) (ht : 0 < T) :
    T * exportYield R F - bestAllowance R.U R.I (fuelPlant R) R.J (fuelBurn R F ρ) 0 1 T =
      T * (fuelYield F (fuelTemperature F) - fuelYield F T) + ρ * Real.sqrt T +
      R.η * (1 - R.r) * sourceGain R.U R.I * (T - min T (saturationDrive R.I R.J)) := by
  rw [bestAllowance, lawsonAllowance, burnSurplus, fuel_envelope R ht]
  simp only [fuelBurn, exportYield, fuel_heating_eq F ht]
  ring

lemma fuel_allowance_le (hr : 0 ≤ ρ) (ht : 0 < T) :
    bestAllowance R.U R.I (fuelPlant R) R.J (fuelBurn R F ρ) 0 1 T ≤ T * exportYield R F := by
  rw [← sub_nonneg, fuel_loss R F ρ ht]
  exact add_nonneg (add_nonneg (mul_nonneg ht.le (sub_nonneg.mpr (fuel_optimal F ht)))
    (mul_nonneg hr (Real.sqrt_nonneg _))) (mul_nonneg (mul_nonneg
      (mul_nonneg R.efficiency.1.le (sub_nonneg.mpr R.draw.2.le)) R.gain.le)
        (sub_nonneg.mpr (min_le_left _ _)))

/-!

## C. Export boundary

-/

/-- Even with a binding current ceiling, funded export requires positive residual
yield and a confinement product strictly greater than its reciprocal. -/
lemma fuel_export_strict (hr : 0 ≤ ρ) (hd : 0 < dt) {z : ℝ}
    (hz : z ∈ fuelProducts R F ρ dt) : 0 < exportYield R F ∧ 1 / exportYield R F < z := by
  obtain ⟨T, ht, k, hk⟩ := hz
  obtain ⟨hv, hlt⟩ := funded_threshold R.J 0 (fuel_inputs R F ρ hd) ht hk
  have ha := fuel_allowance_le R F hr ht
  have hp := pos_of_mul_pos_right (hv.2.2.trans_le ha) ht.le
  refine ⟨hp, lt_of_le_of_lt ?_ hlt⟩
  rw [lawsonThreshold, show (fuelBurn R F ρ).capacity = 1 from rfl, one_mul]
  calc
    _ = T / (T * exportYield R F) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left ht.le hv.2.2 ha

/-- In the absence of radiation the bound is sharp whenever the optimal
temperature is within the current limit. -/
lemma fuel_export_isGLB (hd : 0 < dt) (hj : fuelTemperature F ≤ saturationDrive R.I R.J)
    (hy : 0 < exportYield R F) :
    IsGLB (fuelProducts R F 0 dt) (1 / exportYield R F) := by
  refine ⟨fun _ hz => (fuel_export_strict R F le_rfl hd hz).2.le, ?_⟩
  intro b hb
  have ht := fuel_temperature_pos F
  have ha : bestAllowance R.U R.I (fuelPlant R) R.J (fuelBurn R F 0) 0 1 (fuelTemperature F) =
      fuelTemperature F * exportYield R F := by
    have h := fuel_loss R F 0 ht
    simp only [min_eq_left hj, sub_self, mul_zero, zero_mul, add_zero] at h
    exact (sub_eq_zero.mp h).symm
  have hv : fuelTemperature F ∈
      viableTemperatures R.U R.I (fuelPlant R) R.J (fuelBurn R F 0) 0 1 := by
    refine ⟨ht, ?_, ha.symm ▸ mul_pos ht hy⟩
    rw [fuel_envelope R ht, min_eq_left hj]
    exact mul_pos (mul_pos (sub_pos.mpr R.draw.2) ht) R.gain
  have h := (global_bounds R.J 0 (fuel_inputs R F 0 hd) b).mp hb ⟨_, hv, rfl⟩
  rw [lawsonThreshold, ha, show (fuelBurn R F 0).capacity = 1 from rfl, one_mul,
    show fuelTemperature F / (fuelTemperature F * exportYield R F) =
      1 / exportYield R F by field_simp] at h
  exact h

/-- Lossless return makes the ignition minimum the infimum for positive export. -/
lemma ideal_export_enclosure (hd : 0 < dt) (hj : fuelTemperature F ≤ saturationDrive R.I R.J)
    (he : R.η = 1) (hr : R.r = 0) :
    IsGLB (fuelProducts R F 0 dt) (fuelThreshold F) ∧ fuelThreshold F ∈ fuelInterval F := by
  have h : exportYield R F = fuelYield F (fuelTemperature F) := by simp [exportYield, he, hr]
  have hp : 0 < exportYield R F := h.symm ▸ fuel_yield_pos F (fuel_temperature_pos F)
  exact ⟨by simpa only [h, fuelThreshold] using fuel_export_isGLB R F hd hj hp, fuel_enclosure F⟩

/-- If current can cover the optimum and radiation vanishes, the residual
yield test is necessary and sufficient for some funded export. -/
lemma fuel_export_iff (hd : 0 < dt) (hj : fuelTemperature F ≤ saturationDrive R.I R.J) :
    (fuelProducts R F 0 dt).Nonempty ↔ 0 < exportYield R F := by
  constructor
  · rintro ⟨_, hz⟩
    exact (fuel_export_strict R F le_rfl hd hz).1
  · exact fun h => (fuel_export_isGLB R F hd hj h).nonempty

end ClassicalMechanics.DirectConverter
