/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.PulseOptimality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Recovering field offsets from common voltage
Transport bounds the acceleration discrepancy between particles of the same rank.

## i. Overview

The common label interval covers the electrode gap in each configuration.
The two ends need not occupy the electrodes. Clipping the rank to the label
interval allows translations that leave the gap. The voltage cancels exactly
and only two boundary strips contribute to the estimate.

## ii. Key results

* `offset` controls the offset without prescribing the zero labels.
* `acceleration` converts this to a bound along any matched particle.

## iii. Table of contents

- A. Translation of bounded ranks
- B. Common voltage
- C. Matched particles

## iv. References

RankStability fixes the normalization of charge coordinates.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Rank
open Set MeasureTheory

/-! ## A. Translation of bounded ranks -/

variable {d R l b r s : ℝ} {X Y E H : ℝ → ℝ}

lemma translate (hr : 0 ≤ R) (c : Continuous H)
    (low : ∀ x, l ≤ H x) (high : ∀ x, H x ≤ b) :
    (∫ x in (0:ℝ)..d, H (x+R)) ≤ (∫ x in (0:ℝ)..d, H x) + R*(b-l) := by
  have i := c.intervalIntegrable (μ := volume)
  have a := intervalIntegral.integral_add_adjacent_intervals (i 0 R) (i R (d+R))
  have e := intervalIntegral.integral_add_adjacent_intervals (i 0 d) (i d (d+R))
  have u := intervalIntegral.integral_mono_on (le_add_of_nonneg_right hr : d ≤ d+R)
    (i d _) (intervalIntegrable_const (c := b)) (fun x _ => high x)
  have v := intervalIntegral.integral_mono_on hr
    (intervalIntegrable_const (c := l)) (i 0 R) (fun x _ => low x)
  rw [intervalIntegral.integral_comp_add_right,zero_add]
  rw [intervalIntegral.integral_const,smul_eq_mul] at u v
  linarith

/-- Field values outside the gap may be extended monotonically. -/
structure Cover (l b d r : ℝ) (X E : ℝ → ℝ) : Prop where
  cont : Continuous E
  mono : Monotone E
  full : ∀ x ∈ Icc 0 d, ∃ i ∈ Icc l b, X i = x
  law : ∀ i ∈ Icc l b, E (X i) = 2*(i-r)

/-- Twice the rank, extended without exceeding the available range. -/
def clip (l b r : ℝ) (E : ℝ → ℝ) (x : ℝ) := min (2*b) (max (2*l) (E x + 2*r))

/-! ## B. Common voltage -/

lemma mean (hd : 0 < d) (f : Cover l b d r X E) :
    (∫ x in (0:ℝ)..d, clip l b r E x) = (∫ x in (0:ℝ)..d, E x) + d*(2*r) := by
  have eq : (∫ x in (0:ℝ)..d, clip l b r E x) = ∫ x in (0:ℝ)..d, E x + 2*r := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hd.le]
    intro x hx
    change clip l b r E x = E x + 2*r
    obtain ⟨i,hi,rfl⟩ := f.full x hx
    rw [clip,f.law i hi,max_eq_right (by linarith [hi.1]),min_eq_right (by linarith [hi.2])]
  rw [eq,intervalIntegral.integral_add (f.cont.intervalIntegrable _ _)
    intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul,sub_zero]

lemma side (hd : 0 < d) (hr : 0 ≤ R) (f : Cover l b d r X E) (g : Cover l b d s Y H)
    (vol : (∫ x in (0:ℝ)..d, E x) = ∫ x in (0:ℝ)..d, H x)
    (move : ∀ i ∈ Icc l b, Y i - X i ≤ R) : d*(2*(r-s)) ≤ R*(2*(b-l)) := by
  have c : Continuous (clip l b s H) :=
    continuous_const.min (continuous_const.max (g.cont.add continuous_const))
  have k : Continuous (clip l b r E) :=
    continuous_const.min (continuous_const.max (f.cont.add continuous_const))
  obtain ⟨i,hi,_⟩ := f.full 0 (left_mem_Icc.mpr hd.le)
  have z := translate (d := d) (l := 2*l) (b := 2*b) hr c
    (fun _ => le_min (by linarith [hi.1,hi.2]) (le_max_left _ _)) (fun _ => min_le_left _ _)
  have a := intervalIntegral.integral_mono_on (μ := volume) hd.le (k.intervalIntegrable _ _)
    ((c.comp (continuous_id'.add (continuous_const (y := R)))).intervalIntegrable _ _)
    (by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := f.full x hx
      have q := g.mono (show Y j ≤ X j + R by linarith [move j hj])
      rw [g.law j hj] at q
      change clip l b r E (X j) ≤ clip l b s H (X j + R)
      unfold clip
      rw [f.law j hj]
      exact min_le_min le_rfl (max_le_max le_rfl (by linarith)))
  have m := a.trans z
  rw [mean hd f,mean hd g,vol] at m
  linarith

lemma offset (hd : 0 < d) (hr : 0 ≤ R) (f : Cover l b d r X E) (g : Cover l b d s Y H)
    (vol : (∫ x in (0:ℝ)..d, E x) = ∫ x in (0:ℝ)..d, H x)
    (move : ∀ i ∈ Icc l b, |X i - Y i| ≤ R) : d*|2*(r-s)| ≤ R*(2*(b-l)) := by
  rw [← abs_of_pos hd,← abs_mul,abs_le]
  have a := side hd hr f g vol (fun i hi => by linarith [(abs_le.mp (move i hi)).1])
  have e := side hd hr g f vol.symm (fun i hi => (abs_le.mp (move i hi)).2)
  constructor <;> linarith

/-! ## C. Matched particles -/

lemma acceleration (hd : 0 < d) (hr : 0 ≤ R) (f : Cover l b d r X E)
    (g : Cover l b d s Y H)
    (vol : (∫ x in (0:ℝ)..d, E x) = ∫ x in (0:ℝ)..d, H x)
    (move : ∀ i ∈ Icc l b, |X i - Y i| ≤ R) {i : ℝ} (hi : i ∈ Icc l b) :
    |E (X i) - H (Y i)| ≤ 2*(b-l)/d * R := by
  rw [f.law i hi,g.law i hi,abs_sub_comm,show 2*(i-s)-2*(i-r) = 2*(r-s) by ring,
    div_mul_eq_mul_div,le_div_iff₀ hd,mul_comm _ d,mul_comm _ R]
  exact offset hd hr f g vol move

end TwoStream.Rank
