/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module


public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Thermal reactivity fits on temperature intervals

Integer certificates bound the exponential and the rational shape of a thermal fit.

## i. Overview

Work with the analytical rate fits in Table 1.3, independently of the
single-peak models. Write t for temperature in keV, z for the rational shape
and x for the positive cube root of (3 C₀)³ z/t. The smooth part of the
reactivity divided by temperature is proportional to exp(-x)/(t¹⁰ z⁵)^(1/6).
Dividing the reactivity by the square root of temperature gives exponent seven
instead of ten. The separate narrow boron resonance is outside this definition.

Temperatures in certificates are integer multiples of 0.0001 keV. Exponential
arguments and yield bounds use millionths. Repeated squaring with downward
rounding gives a rational lower bound for exp at either sign of the argument.

## ii. Key results

- `fit_exp_lower` proves the direction of rounding throughout the exponential estimate.
- `fit_shape_bounds` encloses the rational correction on a whole interval.

## iii. Table of contents

- A. Exponential bounds
- B. Rational correction
- C. Thermal fit

## iv. References

* S. Atzeni and J. Meyer-ter-Vehn, The Physics of Inertial Fusion, table 1.3 and
  equations 1.62 to 1.65. [ref: atzeni_2004_inertial_fusion]
-/

@[expose] public section

namespace ClassicalMechanics.DirectConverter

open Real

/-!

## A. Exponential bounds

-/

/-- Denominator for the exponential approximation. -/
def expScale : ℕ := 1000000 * 2 ^ 24

/-- Square k times, rounding down after each step. -/
def floorSquares (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => floorSquares n k ^ 2 / expScale

lemma floor_squares_le (n k : ℕ) {x : ℝ} (h : (n : ℝ) / expScale ≤ exp x) :
    (floorSquares n k : ℝ) / expScale ≤ exp (2 ^ k * x) := by
  have hs : 0 < (expScale : ℝ) := by norm_num [expScale]
  induction k with
  | zero => simpa [floorSquares] using h
  | succ k ih =>
    rw [floorSquares, pow_succ' (2 : ℝ) k, mul_assoc, two_mul, exp_add, ← sq]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) ih 2)
    rw [div_pow]
    field_simp
    exact_mod_cast Nat.div_mul_le_self (floorSquares n k ^ 2) expScale

/-- One tangent inequality and 24 directed squarings. -/
lemma fit_exp_lower (n : ℕ) {x : ℝ} (h : (n : ℝ) ≤ expScale + 1000000 * x) :
    (floorSquares n 24 : ℝ) / expScale ≤ exp x := by
  have he : (n : ℝ) / expScale ≤ exp (x / 2 ^ 24) := by
    apply le_trans _ (add_one_le_exp _)
    norm_num [expScale] at h ⊢
    linarith
  simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ^ 24 ≠ 0)] using
    floor_squares_le n 24 he

/-!

## B. Rational correction

-/

/-- Nonnegative coefficients in ascending order, evaluated on the integer grid. -/
structure RateCubic where
  c₀ : ℕ
  c₁ : ℕ
  c₂ : ℕ
  c₃ : ℕ

/-- Integer evaluation at a grid endpoint. -/
def gridCubic (P : RateCubic) (n : ℕ) : ℕ :=
  P.c₀ + n * (P.c₁ + n * (P.c₂ + n * P.c₃))

/-- Real evaluation, with u equal to 10000 times the temperature in keV. -/
noncomputable def realCubic (P : RateCubic) (u : ℝ) : ℝ :=
  P.c₀ + u * (P.c₁ + u * (P.c₂ + u * P.c₃))

lemma grid_cubic_eq (P : RateCubic) (n : ℕ) :
    (gridCubic P n : ℝ) = realCubic P n := by
  simp [gridCubic, realCubic]

lemma real_cubic_mono (P : RateCubic) {u v : ℝ} (hu : 0 ≤ u) (h : u ≤ v) :
    realCubic P u ≤ realCubic P v := by
  unfold realCubic
  gcongr <;> exact hu.trans h

/-- Difference of two cubics, keeping negative coefficients explicit. -/
structure RateCorrection where
  plus : RateCubic
  minus : RateCubic

/-- Endpoint enclosure, evaluated in the opposite order for negative coefficients. -/
def correctionBound (P : RateCorrection) (l h : ℕ) : ℕ :=
  gridCubic P.plus l - gridCubic P.minus h

/-- Signed correction at scaled temperature u. -/
noncomputable def correctionValue (P : RateCorrection) (u : ℝ) : ℝ :=
  realCubic P.plus u - realCubic P.minus u

lemma fit_shape_bounds (P : RateCorrection) {l h : ℕ} {u : ℝ}
    (hp : 0 < correctionBound P l h) (hl : (l : ℝ) ≤ u) (hu : u ≤ h) :
    (correctionBound P l h : ℝ) ≤ correctionValue P u ∧
      correctionValue P u ≤ (correctionBound P h l : ℝ) := by
  have hn : 0 ≤ u := (Nat.cast_nonneg l).trans hl
  have hb : gridCubic P.minus h ≤ gridCubic P.plus l := (Nat.sub_pos_iff_lt.mp hp).le
  have ht : gridCubic P.minus l ≤ gridCubic P.plus h := by
    suffices (gridCubic P.minus l : ℝ) ≤ gridCubic P.plus h by exact_mod_cast this
    have hm : (gridCubic P.minus h : ℝ) ≤ gridCubic P.plus l := by exact_mod_cast hb
    simp only [grid_cubic_eq] at hm ⊢
    exact (real_cubic_mono _ (by positivity) (hl.trans hu)).trans
      (hm.trans (real_cubic_mono _ (by positivity) (hl.trans hu)))
  rw [correctionBound, correctionBound, Nat.cast_sub hb, Nat.cast_sub ht]
  simp only [grid_cubic_eq, correctionValue]
  exact ⟨sub_le_sub (real_cubic_mono _ (by positivity) hl) (real_cubic_mono _ hn hu),
    sub_le_sub (real_cubic_mono _ hn hu) (real_cubic_mono _ (by positivity) hl)⟩

/-!

## C. Thermal fit

-/

/-- Parameters of a smooth thermal yield, including the chosen energy normalization. -/
structure ThermalFit where
  /-- Numerator of the rational shape. -/
  top : RateCorrection
  /-- Denominator of the rational shape. -/
  bottom : RateCorrection
  /-- 30000 times the coefficient C₀. -/
  barrier : ℕ
  /-- Numerator of the amplitude, including C₀ squared and heating weights. -/
  amplitude : ℕ
  /-- Denominator of the amplitude. -/
  divisor : ℕ
  /-- Temperature exponent after raising to the sixth power. -/
  degree : ℕ

/-- Rational shape z in the reactivity fit. -/
noncomputable def fitShape (F : ThermalFit) (T : ℝ) : ℝ :=
  correctionValue F.top (10000 * T) / correctionValue F.bottom (10000 * T)

/-- Argument of the suppression exponential. -/
noncomputable def fitArgument (F : ThermalFit) (T : ℝ) : ℝ :=
  ((F.barrier : ℝ) ^ 3 * fitShape F T / (10000 ^ 3 * T)) ^ ((3 : ℝ)⁻¹)

/-- Smooth fit in the selected normalization. Only use within the fitted range. -/
noncomputable def thermalYield (F : ThermalFit) (T : ℝ) : ℝ :=
  (F.amplitude : ℝ) / F.divisor * exp (-fitArgument F T) /
    (T ^ F.degree * fitShape F T ^ 5) ^ ((6 : ℝ)⁻¹)

end ClassicalMechanics.DirectConverter
