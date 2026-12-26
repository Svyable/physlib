/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Ion heating from a spectrum of slowing particles

Bound passive ion heating for a fixed total birth energy.

## i. Overview

Assume positive stopping powers α/E for ions and β√E for electrons, with
fixed coefficients. In units of a reference energy U write E = U x².
Then x is a normalized speed and k = β U √U / α is the electron to ion
stopping ratio at U. The ion share of the lost energy is 1/(1+k x³).
Integrate it against 2x dx down to zero. This idealization extrapolates the
drag law to rest and ignores escape, diffusion and external channeling.

Choose U as the mean birth energy. The integrated ion deposit has a
supporting line as a function of birth energy at U. Summing this line
shows that equal birth energies maximize the total ion deposit. The
argument allows zero energies and any finite number of particles.

## ii. Key results

- `slowing_tangent` bounds the integrated deposit by an affine function of energy.
- `equal_birth_max` compares arbitrary spectra with equal birth energies.
- `unit_deposit_bound` certifies a rational ceiling at high electron drag.

## iii. Table of contents

- A. Energy partition
- B. Optimal energy split
- C. A rational integral bound

## iv. References

* W. Kraus, Ion Sources for Fusion, CERN Accelerator School (2012),
  [slide 7](https://cas.web.cern.ch/sites/default/files/lectures/senec-2012/krausi-ii.pdf#page=7),
  for the two stopping terms. [ref: kraus_2012_slowing]
-/

@[expose] public noncomputable section

namespace KineticTheory

open Real MeasureTheory Set

/-!

## A. Energy partition

-/

/-- Ion energy deposited per unit normalized speed, in units of U. -/
def slowingKernel (k x : ℝ) : ℝ := 2 * x / (1 + k * x ^ 3)

/-- Ion energy deposited during slowing from initial energy U v² to rest,
divided by U. -/
def ionDeposit (k v : ℝ) : ℝ := ∫ x in (0 : ℝ)..v, slowingKernel k x

lemma stopping_partition {α β U x : ℝ} (ha : 0 < α) (hb : 0 < β) (hu : 0 < U) (hx : 0 < x) :
    let E := U * x ^ 2
    2 * x * ((α / E) / (α / E + β * √E)) = slowingKernel (β * U * √U / α) x := by
  dsimp only
  rw [Real.sqrt_mul hu.le, Real.sqrt_sq hx.le, slowingKernel]
  field_simp

lemma slowing_integrable {k a b : ℝ} (hk : 0 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (slowingKernel k) volume a b := by
  apply ContinuousOn.intervalIntegrable
  have hd : ContinuousOn (fun x : ℝ => 1 + k * x ^ 3) (uIcc a b) := by fun_prop
  have hn : ContinuousOn (fun x : ℝ => 2 * x) (uIcc a b) := by fun_prop
  exact hn.div hd (fun x hx => by
    have : 0 ≤ x := le_trans (le_min ha hb) hx.1
    exact (show 0 < 1 + k * x ^ 3 by positivity).ne')

lemma ionDeposit_nonneg {k v : ℝ} (hk : 0 ≤ k) (hv : 0 ≤ v) : 0 ≤ ionDeposit k v := by
  apply intervalIntegral.integral_nonneg hv
  intro x hx
  have : 0 ≤ x := hx.1
  unfold slowingKernel
  positivity

/-!

## B. Optimal energy split

-/

lemma slowing_line_integral (k a b : ℝ) :
    (∫ x in a..b, (2 / (1 + k)) * x ^ 1) = (b ^ 2 - a ^ 2) / (1 + k) := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num

/-- Supporting line at unit energy, obtained by comparing incremental
deposition to the ion share at the reference energy. -/
lemma slowing_tangent {k v : ℝ} (hk : 0 ≤ k) (hv : 0 ≤ v) :
    ionDeposit k v ≤ ionDeposit k 1 + (v ^ 2 - 1) / (1 + k) := by
  have hi (a b : ℝ) : IntervalIntegrable (fun x => (2 / (1 + k)) * x ^ 1) volume a b :=
    (by fun_prop : Continuous (fun x : ℝ => (2 / (1 + k)) * x ^ 1)).intervalIntegrable _ _
  unfold ionDeposit
  rcases le_total v 1 with h | h
  · have hm := intervalIntegral.integral_mono_on h (hi v 1)
      (slowing_integrable hk hv zero_le_one) (fun x hx => by
        have hx' := hv.trans hx.1
        rw [slowingKernel, pow_one, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by linarith [mul_le_of_le_one_right hk (pow_le_one₀ (n := 3) hx' hx.2)]))
    rw [slowing_line_integral, one_pow] at hm
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (slowing_integrable hk le_rfl hv) (slowing_integrable hk hv zero_le_one)]
    rw [← neg_sub 1 (v ^ 2), neg_div]
    linarith only [hm]
  · have hm := intervalIntegral.integral_mono_on h (slowing_integrable hk zero_le_one hv)
      (hi 1 v) (fun x hx => by
        have hx' := zero_le_one.trans hx.1
        rw [slowingKernel, pow_one, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by linarith [le_mul_of_one_le_right hk (one_le_pow₀ hx.1 (n := 3))]))
    rw [slowing_line_integral, one_pow] at hm
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (slowing_integrable hk le_rfl zero_le_one) (slowing_integrable hk zero_le_one hv)]
    exact add_le_add_right hm _

lemma equal_birth_max {ι : Type*} [Fintype ι] {k : ℝ} (hk : 0 ≤ k)
    (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (he : ∑ i, v i ^ 2 = (Fintype.card ι : ℝ)) :
    ∑ i, ionDeposit k (v i) ≤ Fintype.card ι * ionDeposit k 1 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => slowing_tangent hk (hv i))
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib, he] at h
  simpa using h

/-!

## C. A rational integral bound

-/

lemma slowing_polynomial {k x : ℝ} (hk : 1 / 3 ≤ k) (hx : 0 ≤ x) :
    slowingKernel k x ≤ 2 * x ^ 1 - (32 / 49) * x ^ 4 + (8 / 49) * x ^ 7 := by
  have hk' : 0 ≤ k := by linarith
  have h : slowingKernel k x ≤ 2 * x / (1 + 1 / 3 * x ^ 3) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (add_le_add_right (mul_le_mul_of_nonneg_right hk (by positivity)) _)
  refine h.trans ((div_le_iff₀ (by positivity)).mpr ?_)
  linarith only [mul_nonneg (show 0 ≤ x ^ 4 by positivity) (sq_nonneg (2 * x ^ 3 - 1))]

lemma unit_deposit_bound {k : ℝ} (hk : 1 / 3 ≤ k) : ionDeposit k 1 ≤ 218 / 245 := by
  have hi (a : ℝ) (n : ℕ) : IntervalIntegrable (fun x => a * x ^ n) volume 0 1 :=
    (by fun_prop : Continuous (fun x : ℝ => a * x ^ n)).intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on zero_le_one
    (slowing_integrable (by linarith : 0 ≤ k) le_rfl zero_le_one)
    (((hi 2 1).sub (hi (32 / 49) 4)).add (hi (8 / 49) 7))
    (fun x hx => slowing_polynomial hk hx.1)
  refine h.trans ?_
  rw [intervalIntegral.integral_add ((hi 2 1).sub (hi (32 / 49) 4)) (hi (8 / 49) 7),
    intervalIntegral.integral_sub (hi 2 1) (hi (32 / 49) 4)]
  simp only [intervalIntegral.integral_const_mul, integral_pow]
  norm_num

end KineticTheory
