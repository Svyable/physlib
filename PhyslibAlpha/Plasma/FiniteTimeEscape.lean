/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.RadialEscape
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Radial loss over a finite observation window

The largest possible displacement grows as a chord until half a turn.

## i. Overview

The planar Lorentz orbit in a uniform field has constant gyroradius. Over an interval
starting at time zero its largest displacement occurs at the earlier of the final
time and half the cyclotron period. This supplies a time-dependent bound on the
initial mass able to reach a circular wall, even for arbitrarily short intervals.

For particles starting on the axis, displacement is radial distance. The loss test
then becomes an equivalence, with wall contact counted as escape.

## ii. Key results

- `displacement_eq` gives the chord length at a specified time.
- `max_displacement` gives its exact maximum over a finite interval.
- `finite_loss_le` restricts possible losses to a velocity-dependent shell.
- `axis_escape_iff` proves sharpness for every observation time.

## iii. Table of contents

- A. Largest chord
- B. Escape during a finite window

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics.
  [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public noncomputable section

namespace Plasma.Cyclotron

open Set MeasureTheory
open scoped Real

/-!

## A. Largest chord

-/

/-- The displacement of the particle relative to its initial position. -/
lemma displacement_eq (ω t : ℝ) (p : ℂ × ℂ) :
    ‖(orbit ω t p).2 - p.2‖ = 2 * |Real.sin (ω * t / 2)| * (‖p.1‖ / |ω|) := by
  rw [position_eq, show p.2 - offset ω p + spin ω t * offset ω p - p.2 =
    (spin ω t - 1) * offset ω p by ring, norm_mul, norm_offset]
  have h : ‖spin ω t - 1‖ = 2 * |Real.sin (ω * t / 2)| := by
    unfold spin
    rw [mul_comm _ Complex.I]
    simp [Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [h]

/-- The maximum chord for a particle of velocity `v` during the first `T` units of time. -/
def reach (ω T : ℝ) (v : ℂ) : ℝ :=
  2 * Real.sin (min (|ω| * T) π / 2) * (‖v‖ / |ω|)

private lemma first_half {ω t : ℝ} (ht : 0 ≤ t) (ha : |ω| * t ≤ π) :
    |Real.sin (ω * t / 2)| = Real.sin (|ω| * t / 2) := by
  have he : |ω * t / 2| = |ω| * t / 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg ht, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hs : |ω * t / 2| ≤ π := by
    rw [he]
    linarith [Real.pi_pos]
  rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi hs, he]

/-- Before a half turn each later time gives a longer chord. Afterwards the
diameter already gives the optimum. -/
lemma displacement_le_reach (ω : ℝ) {t T : ℝ} (ht : t ∈ Icc 0 T) (p : ℂ × ℂ) :
    ‖(orbit ω t p).2 - p.2‖ ≤ reach ω T p.1 := by
  rw [displacement_eq, reach]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    (div_nonneg (norm_nonneg _) (abs_nonneg _))
  rcases le_total (|ω| * T) π with h | h
  · have he := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg ω)
    rw [min_eq_left h, first_half ht.1 (he.trans h)]
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · have hn := mul_nonneg (abs_nonneg ω) ht.1
      linarith [Real.pi_pos]
    · linarith
    · linarith
  · rw [min_eq_right h, Real.sin_pi_div_two]
    exact Real.abs_sin_le_one _

/-- The displacement bound is attained for the given phase point. -/
lemma max_displacement {ω T : ℝ} (hω : ω ≠ 0) (hT : 0 ≤ T) (p : ℂ × ℂ) :
    ∃ t ∈ Icc 0 T, ‖(orbit ω t p).2 - p.2‖ = reach ω T p.1 := by
  have hw := abs_pos.mpr hω
  let t := min (|ω| * T) π / |ω|
  have ht : t ∈ Icc 0 T := by
    refine ⟨div_nonneg (le_min (mul_nonneg hw.le hT) Real.pi_pos.le) hw.le, ?_⟩
    exact (div_le_iff₀' hw).mpr (min_le_left _ _)
  have he : |ω| * t = min (|ω| * T) π := mul_div_cancel₀ _ hw.ne'
  refine ⟨t, ht, ?_⟩
  have hs : |ω| * t ≤ π := he.le.trans (min_le_right _ _)
  rw [displacement_eq, first_half ht.1 hs, he, reach]

/-!

## B. Escape during a finite window

-/

/-- No initial mass outside the velocity-dependent shell can reach the wall by `T`. -/
lemma finite_loss_le (μ : Measure (ℂ × ℂ)) (ω T R : ℝ) :
    μ (escaped (orbit ω) (Icc 0 T) (aperture R)) ≤
      μ {p | ‖p.2‖ < R ∧ R ≤ ‖p.2‖ + reach ω T p.1} := by
  apply measure_mono
  rintro p ⟨hp, t, ht, hout⟩
  have hr : R ≤ ‖(orbit ω t p).2‖ := not_lt.mp hout
  refine ⟨hp, hr.trans ?_⟩
  calc
    _ = ‖p.2 + ((orbit ω t p).2 - p.2)‖ := by rw [add_comm, sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right (displacement_le_reach ω ht p) _)

/-- Exact test for a particle launched from the magnetic axis, including tangency. -/
lemma axis_escape_iff {ω T R : ℝ} (hω : ω ≠ 0) (hT : 0 ≤ T) (hR : 0 < R) (v : ℂ) :
    (v, 0) ∈ escaped (orbit ω) (Icc 0 T) (aperture R) ↔ R ≤ reach ω T v := by
  constructor
  · rintro ⟨_, t, ht, hout⟩
    have hr : R ≤ ‖(orbit ω t (v, 0)).2‖ := not_lt.mp hout
    exact hr.trans (by simpa using displacement_le_reach ω ht (v, 0))
  · intro h
    obtain ⟨t, ht, he⟩ := max_displacement hω hT (v, 0)
    have hr : ‖(orbit ω t (v, 0)).2‖ = reach ω T v := by simpa using he
    exact ⟨by simpa [aperture] using hR, t, ht, not_lt.mpr (h.trans_eq hr.symm)⟩

end Plasma.Cyclotron
