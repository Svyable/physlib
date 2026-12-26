/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module


public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.MaxwellianRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Optimizing the Maxwellian heating rate

The least ignition product of a single peak has an explicit optimizing temperature.

## i. Overview

Divide deposited energy by the thermal capacity per ion, including the electrons.
The resulting heating rate per density divided by temperature is the reciprocal
of the ideal ignition product. Assume that the only loss is confinement loss.

Two logarithmic tangent bounds locate the maximum without a temperature grid.
They also control mixtures. A sum of two channels attains its maximum between
the individual optimal temperatures even if neither optimum works for the sum.

## ii. Key results

- `channel_improves` gives strict improvement towards the optimum.
- `channel_optimal` proves global optimality and sharpness.
- `pair_optimal` confines the two-channel search to a compact interval.

## iii. Table of contents

- A. Channels
- B. Logarithmic comparison
- C. Global optimization

## iv. References

* [ref: atzeni_2004_inertial_fusion] Section 1.4 motivates the thermal average.
  The optimization here is specific to the peak model in `MaxwellianRate`.
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.DirectConverter

open Real Set

/-!

## A. Channels

-/

/-- Parameters of a single channel with positive energy deposition. -/
structure FusionChannel where
  /-- Speed at unit energy, including unit conversions. -/
  speed : ℝ
  /-- Cross section at the peak. -/
  height : ℝ
  /-- Relative energy at the peak. -/
  center : ℝ
  /-- Integer shape parameter. -/
  shape : ℕ
  /-- Charged energy times reaction pair factor divided by heat capacity. -/
  weight : ℝ
  speed_pos : 0 < speed
  height_pos : 0 < height
  center_pos : 0 < center
  shape_pos : 0 < shape
  weight_pos : 0 < weight

variable (C D : FusionChannel)

/-- Heating per density in temperature units, defined by the Maxwellian integral. -/
def channelHeating (T : ℝ) : ℝ :=
  C.weight * maxwellRate C.speed (peakSection C.height C.center C.shape) T

/-- Closed form for heating divided by temperature. -/
def channelYield (T : ℝ) : ℝ :=
  C.weight * peakYield C.speed C.height C.center C.shape T

/-- Temperature maximizing the heating per unit thermal energy. -/
def burnOptimum : ℝ :=
  (2 * C.shape - 1) / (5 * (C.shape / C.center))

lemma channel_heating_eq {T : ℝ} (ht : 0 < T) :
    channelHeating C T = T * channelYield C T := by
  rw [channelHeating, peak_rate_eq _ _ C.center_pos _ ht, channelYield, mul_left_comm]

lemma channel_yield_pos {T : ℝ} (ht : 0 < T) : 0 < channelYield C T :=
  mul_pos C.weight_pos (peak_yield_pos C.speed_pos C.height_pos C.center_pos _ ht)

lemma channel_continuous : ContinuousOn (channelYield C) (Ioi 0) := by
  apply continuousOn_const.mul
  apply continuousOn_const.mul
  refine (continuousOn_id.pow _).div
    (((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow _).mul
      continuousOn_id.sqrt) ?_
  intro T ht
  have ht' : 0 < T := ht
  have := C.center_pos
  dsimp
  positivity

lemma optimum_pos : 0 < burnOptimum C := by
  have hp : (1 : ℝ) ≤ C.shape := by exact_mod_cast C.shape_pos
  have := C.center_pos
  exact div_pos (by linarith) (by positivity)

/-!

## B. Logarithmic comparison

-/

lemma yield_tangent {a b S T : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : 0 < S) (ht : 0 < T) (hne : T ≠ S)
    (h : (T - S) * (a - 5 * b * S) ≤ 0) :
    a * (log T - log S) - (a + 5) * (log (1 + b * T) - log (1 + b * S)) < 0 := by
  have hx : 0 < T / S * ((1 + b * S) / (1 + b * T)) := by positivity
  have hy : 0 < (1 + b * S) / (1 + b * T) := by positivity
  have hn : (1 + b * S) / (1 + b * T) ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq (by positivity)]
    exact fun e => hne (mul_left_cancel₀ hb.ne' (add_left_cancel e)).symm
  have hl := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos hx) ha.le) (mul_lt_mul_of_pos_left
      (log_lt_sub_one_of_pos hy hn) (show (0 : ℝ) < 5 by norm_num))
  rw [log_mul (by positivity) hy.ne', log_div ht.ne' hs.ne',
    log_div (by positivity) (by positivity)] at hl
  have hr : a * (T / S * ((1 + b * S) / (1 + b * T)) - 1) +
      5 * ((1 + b * S) / (1 + b * T) - 1) ≤ 0 := by
    field_simp
    linarith
  linarith

/-- Any move towards the peak, stopping at or before it, improves the yield. -/
lemma channel_improves {S T : ℝ} (hs : 0 < S) (ht : 0 < T) (hne : T ≠ S)
    (h : (T - S) * (burnOptimum C - S) ≤ 0) : channelYield C T < channelYield C S := by
  have hp : (1 : ℝ) ≤ C.shape := by exact_mod_cast C.shape_pos
  have hb : 0 < (C.shape : ℝ) / C.center := div_pos (by linarith) C.center_pos
  have hd : 0 < 5 * (C.shape / C.center) := by positivity
  have h' := mul_nonpos_of_nonpos_of_nonneg h hd.le
  rw [mul_assoc, sub_mul (burnOptimum C), burnOptimum, div_mul_cancel₀ _ hd.ne',
    mul_comm S] at h'
  have hl := yield_tangent (by linarith : 0 < 2 * (C.shape : ℝ) - 1) hb hs ht hne h'
  have hw := C.weight_pos
  have hv := C.speed_pos
  have he := C.height_pos
  have hq := C.center_pos
  have hf := Nat.factorial_pos (C.shape + 1)
  unfold channelYield peakYield
  apply mul_lt_mul_of_pos_left _ hw
  apply mul_lt_mul_of_pos_left _ (by positivity)
  rw [← log_lt_log_iff (by positivity) (by positivity),
    log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_sqrt ht.le, log_sqrt hs.le]
  simp only [log_pow, Nat.cast_add, Nat.cast_ofNat]
  linarith

/-!

## C. Global optimization

-/

lemma channel_optimal {T : ℝ} (ht : 0 < T) :
    channelYield C T ≤ channelYield C (burnOptimum C) := by
  by_cases h : T = burnOptimum C
  · exact h ▸ le_rfl
  exact (channel_improves C (optimum_pos C) ht h (by simp)).le

/-- Two channels at a common temperature can be optimized on a finite interval. -/
lemma pair_optimal (h : burnOptimum C ≤ burnOptimum D) :
    ∃ S ∈ Icc (burnOptimum C) (burnOptimum D), ∀ T : ℝ, 0 < T →
      channelYield C T + channelYield D T ≤ channelYield C S + channelYield D S := by
  have hi : Icc (burnOptimum C) (burnOptimum D) ⊆ Ioi (0 : ℝ) :=
    fun _ ht => lt_of_lt_of_le (optimum_pos C) ht.1
  obtain ⟨S, hs, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h)
    (((channel_continuous C).add (channel_continuous D)).mono hi)
  refine ⟨S, hs, fun T ht => ?_⟩
  rcases lt_or_ge T (burnOptimum C) with h₁ | h₁
  · have hd := channel_improves D (optimum_pos C) ht h₁.ne
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₁.le) (sub_nonneg.mpr h))
    exact (add_le_add (channel_optimal C ht) hd.le).trans (hm (left_mem_Icc.mpr h))
  rcases lt_or_ge (burnOptimum D) T with h₂ | h₂
  · have hc := channel_improves C (optimum_pos D) ht h₂.ne'
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h₂.le) (sub_nonpos.mpr h))
    exact (add_le_add hc.le (channel_optimal D ht)).trans (hm (right_mem_Icc.mpr h))
  exact hm ⟨h₁, h₂⟩

end ClassicalMechanics.DirectConverter
