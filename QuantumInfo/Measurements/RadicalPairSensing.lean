/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import QuantumInfo.Measurements.RadicalPair

/-!
# Inverse calibration for radical pair sensing

A two-state product yield gives sharp response thresholds and simultaneous coupling tests.

## i. Overview

The readout is a binary mixture conditional on the final reaction product.
A scalar coupling converts a calibrated field into a frequency difference.
An optional axial model uses the projected field. These are idealized
transduction laws. They do not establish a biological mechanism.

The deterministic inverse uses a population probability. For finite data,
test each candidate magnitude with the same predictable stake. Larger
ceilings give smaller evidence pathwise, so the true magnitude controls the
chance of ever excluding any valid ceiling. This allows adaptive field
settings and reporting times under conditional calibration at each history.

## ii. Key results

- `Sensor.minimum_iff` and `Sensor.attained` identify the sharp coupling threshold.
- `Sensor.axial_iff` and `Sensor.transverse` delimit inference with unknown orientation.
- `Sensor.simultaneous` bounds false exclusions over all times and all ceilings.

## iii. Table of contents

- A. Calibrated readout
- B. Minimum coupling
- C. Simultaneous inference

## iv. References

The yield comes from `QuantumInfo.Measurements.RadicalPair`. The evidence
process comes from `QuantumInfo.Measurements.SensorEvidence`.
-/

@[expose] public section
noncomputable section

namespace GuessTrial.RadicalPair

/-! ## A. Calibrated readout -/

/-- Readout probabilities for singlet and triplet products. -/
structure Sensor where
  pair : RadicalPair
  dark : Prob
  bright : Prob
  ordered : (dark : ℝ) ≤ (bright : ℝ)

namespace Sensor

variable (s : Sensor)

/-- Difference in trigger probability between pure product types. -/
def contrast : ℝ := (s.bright : ℝ) - (s.dark : ℝ)

/-- A field `B` produces signed splitting `g * B`. The trigger includes both
background and finite conversion efficiency. -/
def response (g B : ℝ) : Prob :=
  Receptor.mix (s.pair.fraction (g * B)) s.dark s.bright

lemma excess (g B : ℝ) :
    (s.response g B : ℝ) - (s.dark : ℝ) =
      s.contrast * (g * B) ^ 2 / (2 * (s.pair.rate ^ 2 + (g * B) ^ 2)) := by
  simp only [response, Receptor.mix, fraction, contrast]
  ring

/-- Sign reversal of the coupling is invisible to this readout. -/
lemma sign_blind (g B : ℝ) : s.response (-g) B = s.response g B := by
  unfold response
  rw [neg_mul]
  have h : s.pair.fraction (-(g * B)) = s.pair.fraction (g * B) := by
    apply Subtype.ext
    simp only [fraction, neg_sq]
  rw [h]

/-- The saturation excess cannot be reached at finite splitting. -/
lemma below_half (g B : ℝ) (hc : 0 < s.contrast) :
    2 * ((s.response g B : ℝ) - (s.dark : ℝ)) < s.contrast := by
  rw [s.excess, ← mul_div_assoc, div_lt_iff₀ (s.pair.denom_pos _)]
  linarith only [mul_pos hc (pow_pos s.pair.positive 2)]

lemma response_mono {g G : ℝ} (hg : |g| ≤ |G|) (B : ℝ) :
    (s.response g B : ℝ) ≤ (s.response G B : ℝ) := by
  rw [← sub_le_sub_iff_right (s.dark : ℝ), s.excess, s.excess,
    div_le_div_iff₀ (s.pair.denom_pos _) (s.pair.denom_pos _)]
  have h : (g * B) ^ 2 ≤ (G * B) ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr hg) (sq_nonneg _)
  have hc : 0 ≤ s.contrast := sub_nonneg.mpr s.ordered
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hc (sq_nonneg s.pair.rate))]

/-! ## B. Minimum coupling -/

/-- Minimum magnitude of one factor given the other nonzero factor and a
target excess `δ` strictly below half contrast. -/
def minimum (δ B : ℝ) : ℝ :=
  Real.sqrt (2 * δ * s.pair.rate ^ 2 / (s.contrast - 2 * δ)) / |B|

/-- Exact inverse calibration, including the boundary. -/
lemma minimum_iff {B δ : ℝ} (hB : B ≠ 0) (hδ : 2 * δ < s.contrast) (g : ℝ) :
    δ ≤ (s.response g B : ℝ) - (s.dark : ℝ) ↔ s.minimum δ B ≤ |g| := by
  rw [s.excess, le_div_iff₀ (s.pair.denom_pos _), minimum, div_le_iff₀ (abs_pos.mpr hB),
    ← abs_mul, Real.sqrt_le_iff, and_iff_right (abs_nonneg _), sq_abs,
    div_le_iff₀ (sub_pos.mpr hδ)]
  constructor <;> intro h <;> linarith only [h]

/-- With calibrated coupling the same formula gives the minimum field. -/
lemma field_iff {g δ : ℝ} (hg : g ≠ 0) (hδ : 2 * δ < s.contrast) (B : ℝ) :
    δ ≤ (s.response g B : ℝ) - (s.dark : ℝ) ↔ s.minimum δ g ≤ |B| := by
  rw [show s.response g B = s.response B g by
    unfold response
    rw [mul_comm g]]
  exact s.minimum_iff hg hδ B

/-- At the inferred minimum, the excess is exactly the requested amount. -/
lemma attained {B δ : ℝ} (hB : B ≠ 0) (hd : 0 ≤ δ) (hδ : 2 * δ < s.contrast) :
    (s.response (s.minimum δ B) B : ℝ) - (s.dark : ℝ) = δ := by
  have h := sub_pos.mpr hδ
  have he : (s.minimum δ B * B) ^ 2 * (s.contrast - 2 * δ) = 2 * δ * s.pair.rate ^ 2 := by
    rw [← sq_abs (s.minimum δ B * B), abs_mul, abs_of_nonneg
      (show 0 ≤ s.minimum δ B from div_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)),
      minimum, div_mul_cancel₀ _ (abs_pos.mpr hB).ne', Real.sq_sqrt
        (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd) (sq_nonneg _)) h.le),
      div_mul_cancel₀ _ h.ne']
  rw [s.excess, div_eq_iff (s.pair.denom_pos _).ne']
  linarith only [he]

/-- In an axial model only the field projection onto a molecular axis enters
the splitting. Even with unknown orientation the coupling floor is sharp.
Alignment realizes it, while a transverse field gives no excess. -/
lemma axial_iff {B δ : ℝ} (hB : B ≠ 0) (hδ : 2 * δ < s.contrast) (g : ℝ) :
    (∃ θ : ℝ, δ ≤ (s.response g (B * Real.cos θ) : ℝ) - (s.dark : ℝ)) ↔
      s.minimum δ B ≤ |g| := by
  constructor
  · rintro ⟨θ, h⟩
    have he : s.response g (B * Real.cos θ) = s.response (g * Real.cos θ) B := by
      unfold response
      rw [show g * (B * Real.cos θ) = g * Real.cos θ * B by ring]
    rw [he, s.minimum_iff hB hδ, abs_mul] at h
    exact h.trans (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  · intro h
    refine ⟨0, ?_⟩
    rw [Real.cos_zero, mul_one, s.minimum_iff hB hδ]
    exact h

/-- A transverse field cannot impose any strictly positive sensitivity floor
uniformly over orientations, even for arbitrarily strong coupling. -/
lemma transverse (g B : ℝ) :
    (s.response g (B * Real.cos (Real.pi / 2)) : ℝ) = (s.dark : ℝ) := by
  rw [← sub_eq_zero, s.excess, Real.cos_pi_div_two]
  simp

/-! ## C. Simultaneous inference -/

/-- A common predictable stake is used across all candidate couplings. -/
def test (device : History → Sensor) (field : History → ℝ) (stake : History → Prob)
    (G : ℝ) : Strategy :=
  sensorScore (fun h ↦ (device h).response G (field h)) stake

variable (device : History → Sensor) (field : History → ℝ) (stake : History → Prob)

/-- Evidence against a larger ceiling is always weaker on the same history. -/
lemma nested {g G : ℝ} (hg : |g| ≤ |G|) (h : History) :
    (test device field stake G).wealth h ≤ (test device field stake g).wealth h := by
  induction h with
  | nil => exact le_rfl
  | cons x h ih =>
    have hcap := (device h).response_mono hg (field h)
    have hs := (stake h).2.1
    have hn := (test device field stake G).wealth_nonneg h
    have hm := (test device field stake g).nonneg h
    cases x with
    | hit =>
      rw [Strategy.wealth, Strategy.wealth]
      exact mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (sub_le_sub_left hcap 1) hs)) ih hn hm.1
    | miss =>
      rw [Strategy.wealth, Strategy.wealth]
      exact mul_le_mul (sub_le_sub_left (mul_le_mul_of_nonneg_left hcap hs) 1) ih hn hm.2
    | discard => exact ih

open scoped Classical

/-- For coverage analysis only. A false exclusion occurs if any ceiling at
least as large as the true magnitude is rejected at this history. -/
def falseExclusion (g T : ℝ) (h : History) : Bool :=
  decide (∃ G : ℝ, |g| ≤ G ∧ T ≤ (test device field stake G).wealth h)

/-- Simultaneous coverage over all finite times and all real nonnegative
ceilings. The analyst may select the reported ceiling after seeing the data.
The device, field and common stake may adapt to earlier outcomes. -/
lemma simultaneous (g : ℝ) {T : ℝ} (hT : 0 < T) :
    stopped (fun h ↦ binaryLaw ((device h).response g (field h)))
      (falseExclusion device field stake g T) (fun _ ↦ 1) ≤ 1 / T := by
  let p := fun h ↦ (device h).response g (field h)
  have hc : Calibrated (fun h ↦ binaryLaw (p h)) (test device field stake g) := by
    intro h
    change (binaryLaw (p h)).mean ((sensorScore p stake).up h)
      ((sensorScore p stake).down h) 1 ≤ 1
    rw [sensor_mean, sub_self, mul_zero, add_zero]
  have hp (h) (hh : falseExclusion device field stake g T h = true) :
      1 * T ≤ (test device field stake g).wealth h := by
    unfold falseExclusion at hh
    obtain ⟨G, hG, hcross⟩ := of_decide_eq_true hh
    rw [one_mul]
    exact hcross.trans (nested device field stake (hG.trans (le_abs_self G)) h)
  exact (stopped_limit (falseExclusion device field stake g T) (fun _ ↦ 1)
    (test device field stake g) hc hT (fun _ ↦ zero_le_one) hp).2

end Sensor

end GuessTrial.RadicalPair

end
