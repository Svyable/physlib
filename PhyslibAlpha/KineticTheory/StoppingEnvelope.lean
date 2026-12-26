/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.KineticTheory.Maxwellian.FastIonSlowing
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Ion deposition with a low energy cutoff

Maximize the possible ion deposit without continuing a fast-particle drag law to rest.

## i. Overview

Use the normalized speed and energy of FastIonSlowing. Assume only an upper
bound on ion deposition above a cutoff speed u. Below u allow all remaining
energy to go to ions. A particle born below the cutoff can deposit its entire
birth energy. The fast law may underestimate the actual electron drag.

The resulting upper bound is attained by taking equality above the cutoff
and depositing every remaining unit of energy into ions. For a fixed number
of particles with mean normalized energy one, equal birth energies maximize
this bound. A polynomial comparison gives a rational certificate on the
remaining interval from u to one.

## ii. Key results

- `cutoff_deposit_bound` covers general integrable deposition rates.
- `cutoff_spectrum_bound` handles every finite normalized birth spectrum.
- `cutoff_polynomial_bound` gives an explicit upper bound without quadrature.

## iii. Table of contents

- A. Unresolved low energy deposition
- B. Spectral maximum
- C. Polynomial certificate

## iv. References

* W. Kraus, Ion Sources for Fusion, CERN Accelerator School (2012),
  [slide 7](https://cas.web.cern.ch/sites/default/files/lectures/senec-2012/krausi-ii.pdf#page=7),
  for the two stopping terms. [ref: kraus_2012_slowing]
-/

@[expose] public noncomputable section

namespace KineticTheory

open MeasureTheory Set

/-!

## A. Unresolved low energy deposition

-/

/-- Maximum normalized energy credited to ions when the fast law is
used only above u and v is the birth speed. -/
def cutoffDeposit (k u v : ℝ) : ℝ :=
  (min u v) ^ 2 + ∫ x in min u v..v, slowingKernel k x

/-- The unresolved part is bounded only by energy conservation. The
function f gives the ion energy per unit normalized speed above the cutoff. -/
lemma cutoff_deposit_bound {k u v B : ℝ} (hk : 0 ≤ k) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hB : B ≤ (min u v) ^ 2) {f : ℝ → ℝ} (hi : IntervalIntegrable f volume (min u v) v)
    (hf : ∀ x ∈ Icc (min u v) v, f x ≤ slowingKernel k x) :
    B + (∫ x in min u v..v, f x) ≤ cutoffDeposit k u v :=
  add_le_add hB (intervalIntegral.integral_mono_on (min_le_right _ _) hi
    (slowing_integrable hk (le_min hu hv) hv) hf)

lemma cutoff_deposit_eq {k u v : ℝ} (hk : 0 ≤ k) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    cutoffDeposit k u v = ionDeposit k v + ((min u v) ^ 2 - ionDeposit k (min u v)) := by
  have hm := le_min hu hv
  unfold cutoffDeposit ionDeposit
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (slowing_integrable hk le_rfl hm) (slowing_integrable hk hm hv)]
  ring

/-- Raising the cutoff can only increase the maximum possible deposit. -/
lemma tail_gain_mono {k a b : ℝ} (hk : 0 ≤ k) (ha : 0 ≤ a) (hab : a ≤ b) :
    a ^ 2 - ionDeposit k a ≤ b ^ 2 - ionDeposit k b := by
  have hi : IntervalIntegrable (fun x : ℝ => (2 / (1 + 0)) * x ^ 1) volume a b :=
    (by fun_prop : Continuous (fun x : ℝ => (2 / (1 + 0)) * x ^ 1)).intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on hab (slowing_integrable hk ha (ha.trans hab))
    hi (fun x hx => by
      have hx' := ha.trans hx.1
      rw [slowingKernel, pow_one, add_zero, div_one]
      exact div_le_self (by positivity) (le_add_of_nonneg_right (by positivity)))
  rw [slowing_line_integral, add_zero, div_one] at h
  unfold ionDeposit
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (slowing_integrable hk le_rfl ha) (slowing_integrable hk ha (ha.trans hab))]
  linarith

/-!

## B. Spectral maximum

-/

/-- The RHS is attained by v identically one. -/
lemma cutoff_spectrum_bound {ι : Type*} [Fintype ι] {k u : ℝ}
    (hk : 0 ≤ k) (hu : u ∈ Icc (0 : ℝ) 1) (v : ι → ℝ)
    (hv : ∀ j, 0 ≤ v j) (he : ∑ j, v j ^ 2 = (Fintype.card ι : ℝ)) :
    ∑ j, cutoffDeposit k u (v j) ≤ Fintype.card ι * cutoffDeposit k u 1 := by
  have h (j : ι) : cutoffDeposit k u (v j) ≤ ionDeposit k (v j) + (u ^ 2 - ionDeposit k u) := by
    rw [cutoff_deposit_eq hk hu.1 (hv j)]
    exact add_le_add_right (tail_gain_mono hk (le_min hu.1 (hv j)) (min_le_left _ _)) _
  refine (Finset.sum_le_sum (fun j _ => h j)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    cutoff_deposit_eq hk hu.1 zero_le_one, min_eq_left hu.2, mul_add]
  exact add_le_add_left (equal_birth_max hk v hv he) _

/-!

## C. Polynomial certificate

-/

/-- Use a reciprocal drag bound a and a tangent at x³ = 1/2. -/
lemma drag_majorant {k a x : ℝ} (ha : 0 < a) (hk : 1 / a ≤ k) (hx : 0 ≤ x) :
    slowingKernel k x ≤ 2 * x ^ 1 - (2 * (a + 1) / (a + 1 / 2) ^ 2) * x ^ 4 +
      (2 / (a + 1 / 2) ^ 2) * x ^ 7 := by
  have h : slowingKernel k x ≤ 2 * x / (1 + 1 / a * x ^ 3) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (add_le_add_right (mul_le_mul_of_nonneg_right hk (by positivity)) _)
  refine h.trans ?_
  field_simp
  linarith only [mul_nonneg (show 0 ≤ x ^ 4 by positivity) (sq_nonneg (2 * x ^ 3 - 1))]

lemma cutoff_polynomial_bound {k a u : ℝ} (ha : 0 < a) (hk : 1 / a ≤ k)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    cutoffDeposit k u 1 ≤ 1 - (2 * (a + 1) / (a + 1 / 2) ^ 2) * ((1 - u ^ 5) / 5) +
      (2 / (a + 1 / 2) ^ 2) * ((1 - u ^ 8) / 8) := by
  let A := 2 * (a + 1) / (a + 1 / 2) ^ 2
  let B := 2 / (a + 1 / 2) ^ 2
  have hi (c : ℝ) (n : ℕ) : IntervalIntegrable (fun x => c * x ^ n) volume u 1 :=
    (by fun_prop : Continuous (fun x : ℝ => c * x ^ n)).intervalIntegrable _ _
  have hk' : 0 ≤ k := le_trans (by positivity) hk
  have h := intervalIntegral.integral_mono_on hu.2 (slowing_integrable hk' hu.1 zero_le_one)
    (((hi 2 1).sub (hi A 4)).add (hi B 7)) (fun x hx => drag_majorant ha hk (hu.1.trans hx.1))
  rw [cutoffDeposit, min_eq_left hu.2]
  refine (add_le_add_right h (u ^ 2)).trans ?_
  rw [intervalIntegral.integral_add ((hi 2 1).sub (hi A 4)) (hi B 7),
    intervalIntegral.integral_sub (hi 2 1) (hi A 4)]
  simp only [intervalIntegral.integral_const_mul, integral_pow]
  unfold A B
  norm_num
  ring

end KineticTheory
