/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module


public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Maxwellian reactivity from cross sections

The relative-energy distribution gives an exact thermal rate for a family of peak models.

## i. Overview

Start with the nonrelativistic Maxwell distribution of relative kinetic energy at
a common ion temperature. Temperature includes Boltzmann's constant. In consistent
units the speed at unit energy is √(2 / μ) where μ is reduced mass. An area
conversion can be absorbed into the speed factor.

The model cross section is a peak height times the p-th power of x exp(1 - x),
where x is energy divided by peak energy. This is an analytic approximation chosen
here. It captures one peak and does not describe low-energy tunnelling or secondary
resonances. Its Maxwellian integral is a gamma moment.

## ii. Key results

- `maxwell_normalized` integrates the relative-energy density to one.
- `maxwell_rate_eq` derives the energy integral for a general cross section.
- `peak_rate_eq` evaluates it exactly at every positive temperature.

## iii. Table of contents

- A. Maxwellian average
- B. Peak cross sections
- C. Evaluation of the integral

## iv. References

* [ref: atzeni_2004_inertial_fusion] Section 1.4 on Maxwellian averaging.
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.DirectConverter

open MeasureTheory Real Set

/-!

## A. Maxwellian average

-/

/-- Density per unit relative energy, used on the positive half-line. -/
def relativeDensity (T E : ℝ) : ℝ :=
  2 / (√π * T * √T) * (√E * exp (-(1 / T * E)))

lemma maxwell_normalized {T : ℝ} (ht : 0 < T) :
    ∫ E in Ioi (0 : ℝ), relativeDensity T E = 1 := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2 + 1) (r := 1 / T)
    (by norm_num) (by positivity)
  rw [add_sub_cancel_right, one_div_one_div, rpow_add ht, rpow_one, Gamma_add_one (by norm_num),
    Gamma_one_half_eq] at h
  simp_rw [← sqrt_eq_rpow] at h
  unfold relativeDensity
  rw [integral_const_mul, h]
  field_simp

/-- Average of cross section times speed against the relative-energy density.
Use for integrable rates, with v the speed factor and σ the cross section. -/
def maxwellRate (v : ℝ) (σ : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ E in Ioi (0 : ℝ), σ E * (v * √E) * relativeDensity T E

/-- Combining the two square roots gives the energy-weighted Laplace integral. -/
lemma maxwell_rate_eq (v : ℝ) (σ : ℝ → ℝ) (T : ℝ) :
    maxwellRate v σ T = 2 * v / (√π * T * √T) *
      ∫ E in Ioi (0 : ℝ), σ E * E * exp (-(1 / T * E)) := by
  rw [maxwellRate, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro E he
  unfold relativeDensity
  dsimp only
  have h : √E * √E = E := mul_self_sqrt (le_of_lt he)
  linear_combination (2 * v * σ E * exp (-(1 / T * E)) / (√π * T * √T)) * h

/-!

## B. Peak cross sections

-/

/-- Single peak of height s at energy q with integer shape p. -/
def peakSection (s q : ℝ) (p : ℕ) (E : ℝ) : ℝ :=
  s * (E / q * exp (1 - E / q)) ^ p

lemma peak_at_center (s : ℝ) {q : ℝ} (hq : 0 < q) (p : ℕ) :
    peakSection s q p q = s := by
  simp [peakSection, hq.ne']

lemma peak_le_height {s q E : ℝ} (hs : 0 ≤ s) (hq : 0 < q) (p : ℕ) (he : 0 ≤ E) :
    peakSection s q p E ≤ s := by
  apply mul_le_of_le_one_right hs
  refine pow_le_one₀ (by positivity) ?_
  rw [← neg_sub, exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
  simpa using add_one_le_exp (E / q - 1)

/-!

## C. Evaluation of the integral

-/

lemma peak_integrand (s q : ℝ) (p : ℕ) (T E : ℝ) :
    peakSection s q p E * E * exp (-(1 / T * E)) =
      s * (exp 1 / q) ^ p * (E ^ (p + 1) * exp (-((1 / T + p / q) * E))) := by
  have hp (x : ℝ) : exp x ^ p = exp (p * x) := by
    rw [← exp_log (pow_pos (exp_pos x) p), log_pow, log_exp]
  rw [peakSection, mul_pow, hp, div_pow, div_pow, hp, pow_succ]
  rw [show -((1 / T + p / q) * E) = p * (1 - E / q) + -(1 / T * E) - p * 1 by ring,
    exp_sub, exp_add]
  field_simp

/-- Closed form for reactivity per unit temperature. -/
def peakYield (v s q : ℝ) (p : ℕ) (T : ℝ) : ℝ :=
  2 * v * s * (exp 1 / q) ^ p * (p + 1).factorial / √π *
    (T ^ p / ((1 + p / q * T) ^ (p + 2) * √T))

lemma peak_moment (p : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫ E in Ioi (0 : ℝ), E ^ (p + 1) * exp (-(b * E)) =
      (1 / b) ^ (p + 2) * (p + 1).factorial := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := ↑(p + 1) + 1) (by positivity) hb
  rw [add_sub_cancel_right, Gamma_nat_eq_factorial, ← Nat.cast_succ] at h
  simp_rw [rpow_natCast] at h
  exact h

/-- The Maxwellian average of a peak, with no quadrature or energy cutoff. -/
lemma peak_rate_eq (v s : ℝ) {q : ℝ} (hq : 0 < q) (p : ℕ) {T : ℝ} (ht : 0 < T) :
    maxwellRate v (peakSection s q p) T = T * peakYield v s q p T := by
  rw [maxwell_rate_eq]
  simp_rw [peak_integrand]
  rw [integral_const_mul, peak_moment p (by positivity),
    show 1 / (1 / T + p / q) = T / (1 + p / q * T) by field_simp,
    div_pow _ _ (p + 2), pow_add T p, peakYield]
  field_simp

lemma peak_yield_pos {v s q T : ℝ} (hv : 0 < v) (hs : 0 < s) (hq : 0 < q)
    (p : ℕ) (ht : 0 < T) : 0 < peakYield v s q p T := by
  have hf := Nat.factorial_pos (p + 1)
  unfold peakYield
  positivity

/-- Positive model rates are genuine integrals. -/
lemma peak_integrable {v s q T : ℝ} (hv : 0 < v) (hs : 0 < s) (hq : 0 < q)
    (p : ℕ) (ht : 0 < T) :
    IntegrableOn (fun E => peakSection s q p E * (v * √E) * relativeDensity T E) (Ioi 0) := by
  by_contra h
  have hr : 0 < maxwellRate v (peakSection s q p) T :=
    (peak_rate_eq v s hq p ht).symm ▸ mul_pos ht (peak_yield_pos hv hs hq p ht)
  exact hr.ne' (integral_undef h)

end ClassicalMechanics.DirectConverter
