/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.LorentzCharacteristics
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!

# Sharp radial escape in a uniform magnetic field

The farthest radius reached during one cyclotron period determines the absorbing loss.

## i. Overview

Use the planar Lorentz characteristics with nonzero signed frequency. An orbit
traces a circle whose centre is the initial position minus the initial velocity
divided by the complex rotation rate. Its maximum distance from the origin is the
distance to the centre plus the gyroradius. Both signs of charge are allowed.

The plasma region is an open disk in position with unrestricted velocities. Touching
the wall counts as escape. After one period the endpoint inventory is unchanged,
even when the absorbing loss is positive. A second bound uses only the initial
radius and speed. Its factor of two is attained by particles starting on the axis.

## ii. Key results

- `exists_peak` proves attainment in a single period.
- `escaped_eq` characterizes exactly the particles that touch or pass the wall.
- `survival_balance` gives the mass remaining after absorption.
- `axis_peak` proves sharpness of the two-gyroradius bound.

## iii. Table of contents

- A. The radial envelope
- B. Attainment and return
- C. Absorption at a circular wall

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics.
  [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public noncomputable section

namespace Plasma.Cyclotron

open Set MeasureTheory
open scoped Real

/-!

## A. The radial envelope

-/

/-- Time for one full rotation at a nonzero signed frequency. -/
def period (ω : ℝ) : ℝ := 2 * π / |ω|

/-- Displacement from the guiding centre at time zero. -/
def offset (ω : ℝ) (p : ℂ × ℂ) : ℂ := p.1 / rate ω

/-- Farthest radius of the gyro-orbit. -/
def peak (ω : ℝ) (p : ℂ × ℂ) : ℝ := ‖p.2 - offset ω p‖ + ‖offset ω p‖

lemma norm_offset (ω : ℝ) (p : ℂ × ℂ) : ‖offset ω p‖ = ‖p.1‖ / |ω| := by
  simp [offset, rate]

lemma position_eq (ω t : ℝ) (p : ℂ × ℂ) :
    (orbit ω t p).2 = p.2 - offset ω p + spin ω t * offset ω p := by
  simp only [orbit, offset, mul_div_assoc]
  ring

/-- Upper bound at every time, with the initial gyrophase retained. -/
lemma radius_le_peak (ω t : ℝ) (p : ℂ × ℂ) : ‖(orbit ω t p).2‖ ≤ peak ω p := by
  rw [position_eq]
  unfold peak
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_spin, one_mul])

/-- Without the initial phase, two gyroradii suffice. -/
lemma peak_le (ω : ℝ) (p : ℂ × ℂ) : peak ω p ≤ ‖p.2‖ + 2 * (‖p.1‖ / |ω|) := by
  rw [← norm_offset, two_mul, ← add_assoc]
  exact add_le_add_left (norm_sub_le _ _) _

/-!

## B. Attainment and return

-/

lemma spin_periodic {ω : ℝ} (hω : ω ≠ 0) : Function.Periodic (spin ω) (period ω) := by
  intro t
  unfold spin period
  rw [mul_add]
  rcases lt_or_gt_of_ne hω with hn | hp
  · rw [abs_of_neg hn, div_neg, mul_neg, mul_div_cancel₀ _ hω]
    simp only [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact Complex.exp_mul_I_periodic.neg (ω * t)
  · rw [abs_of_pos hp, mul_div_cancel₀ _ hω]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact Complex.exp_mul_I_periodic (ω * t)

/-- In the absence of absorption, every particle returns to its initial phase point. -/
lemma orbit_period {ω : ℝ} (hω : ω ≠ 0) (p : ℂ × ℂ) : orbit ω (period ω) p = p := by
  have hs : spin ω (period ω) = spin ω 0 := by
    simpa only [zero_add] using spin_periodic hω 0
  calc
    _ = orbit ω 0 p := by simp only [orbit, hs]
    _ = p := orbit_zero ω p

private lemma exists_spin {ω : ℝ} (hω : ω ≠ 0) (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ t ∈ Icc 0 (period ω), spin ω t = z := by
  have hp : 0 < period ω := div_pos Real.two_pi_pos (abs_pos.mpr hω)
  let s := Complex.arg z / ω
  refine ⟨toIcoMod hp 0 s, Ico_subset_Icc_self (toIcoMod_mem_Ico' hp s), ?_⟩
  rw [toIcoMod, (spin_periodic hω).sub_zsmul_eq]
  unfold spin s
  rw [mul_div_cancel₀ _ hω]
  simpa only [hz, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I z

/-- Align the displacement with the centre, including zero speed and zero centre. -/
lemma exists_peak {ω : ℝ} (hω : ω ≠ 0) (p : ℂ × ℂ) :
    ∃ t ∈ Icc 0 (period ω), ‖(orbit ω t p).2‖ = peak ω p := by
  let d := offset ω p
  let c := p.2 - d
  let u := Complex.exp (Complex.arg c * Complex.I)
  let v := Complex.exp (Complex.arg d * Complex.I)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hv : ‖v‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hc : (‖c‖ : ℂ) * u = c := Complex.norm_mul_exp_arg_mul_I _
  have hd : (‖d‖ : ℂ) * v = d := Complex.norm_mul_exp_arg_mul_I _
  obtain ⟨t, ht, he⟩ := exists_spin hω (u / v) (by rw [norm_div, hu, hv, div_one])
  refine ⟨t, ht, ?_⟩
  rw [position_eq, he]
  change ‖c + u / v * d‖ = ‖c‖ + ‖d‖
  have halign : c + u / v * d = ((‖c‖ + ‖d‖ : ℝ) : ℂ) * u := by
    rw [Complex.ofReal_add, add_mul, hc]
    have hn : v ≠ 0 := Complex.exp_ne_zero _
    conv_lhs =>
      rhs
      rhs
      rw [← hd]
    rw [mul_left_comm, div_mul_cancel₀ _ hn]
  rw [halign, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]

/-- A particle released on the axis reaches exactly two gyroradii. -/
lemma axis_peak {ω : ℝ} (hω : ω ≠ 0) (v : ℂ) :
    ∃ t ∈ Icc 0 (period ω), ‖(orbit ω t (v, 0)).2‖ = 2 * (‖v‖ / |ω|) := by
  simpa [peak, norm_offset, two_mul] using exists_peak hω (v, 0)

/-!

## C. Absorption at a circular wall

-/

/-- An open circular aperture with no velocity cutoff. -/
def aperture (R : ℝ) : Set (ℂ × ℂ) := {p | ‖p.2‖ < R}

/-- On any observation window only particles starting within two gyroradii
of the wall can escape. This applies to arbitrary initial particle measures. -/
lemma loss_le_shell (μ : Measure (ℂ × ℂ)) (ω R : ℝ) (I : Set ℝ) :
    μ (escaped (orbit ω) I (aperture R)) ≤
      μ {p | ‖p.2‖ < R ∧ R ≤ ‖p.2‖ + 2 * (‖p.1‖ / |ω|)} := by
  apply measure_mono
  rintro p ⟨hp, t, _, ht⟩
  have h : R ≤ ‖(orbit ω t p).2‖ := not_lt.mp ht
  exact ⟨hp, h.trans ((radius_le_peak ω t p).trans (peak_le ω p))⟩

/-- Exact loss set, including tangency, for any window containing a full period. -/
lemma escaped_eq {ω : ℝ} (hω : ω ≠ 0) {T : ℝ} (hT : period ω ≤ T) (R : ℝ) :
    escaped (orbit ω) (Icc 0 T) (aperture R) =
      {p | ‖p.2‖ < R ∧ R ≤ peak ω p} := by
  ext p
  constructor
  · rintro ⟨hp, t, _, ht⟩
    have h : R ≤ ‖(orbit ω t p).2‖ := not_lt.mp ht
    exact ⟨hp, h.trans (radius_le_peak ω t p)⟩
  · rintro ⟨hp, he⟩
    obtain ⟨t, ht, hr⟩ := exists_peak hω p
    exact ⟨hp, t, ⟨ht.1, ht.2.trans hT⟩, not_lt.mpr (he.trans_eq hr.symm)⟩

/-- A measurable partition of the initial inventory into survivors and losses. -/
lemma survival_balance (μ : Measure (ℂ × ℂ)) {ω : ℝ} (hω : ω ≠ 0)
    {T : ℝ} (hT : period ω ≤ T) (R : ℝ) :
    μ {p | p ∈ aperture R ∧ ∀ t ∈ Icc 0 T, orbit ω t p ∈ aperture R} +
      μ {p | ‖p.2‖ < R ∧ R ≤ peak ω p} = μ (aperture R) := by
  rw [← escaped_eq hω hT]
  apply absorbing_balance
  rw [escaped_eq hω hT]
  have hc : Continuous (peak ω) := by
    unfold peak offset
    fun_prop
  have hd : Continuous (fun p : ℂ × ℂ => ‖p.2‖) := continuous_snd.norm
  exact (measurableSet_lt hd.measurable measurable_const).inter
    (measurableSet_le measurable_const hc.measurable)

end Plasma.Cyclotron
