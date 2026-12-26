/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Physlib.Thermodynamics.Temperature.Basic

/-!

# Independent activated escape channels

## i. Overview

Independent first-order escape channels with activation barriers E and
attempt rates ν have total rate Σ ν exp(-E β), where β is inverse
temperature in reciprocal energy units. This is a conditional screening
model, not a claim about the kinetics of any particular material.

## ii. Key results

* `ActivatedEscape.scheduleSurvival_eq_exp`: exact finite piecewise survival.
* `ActivatedEscape.escapeRate_convex`: total rate is convex in inverse temperature.
* `ActivatedEscape.scheduleSurvival_le_constant`: constant inverse temperature maximizes survival.
* `ActivatedEscape.scheduleSurvival_lt_constant`: strict gain for a nonconstant schedule.
* `ActivatedEscape.temperature_average_counterexample`: raw temperature is not interchangeable.

## iii. Table of contents

- A. Rate and finite piecewise survival
- B. Weighted inverse-temperature certificate
- C. Temperature convention and counterexample

## iv. References

* IUPAC Gold Book, Arrhenius equation, https://doi.org/10.1351/goldbook.A00446.
  Here barriers are per-particle energies, rather than molar energies.
* Original screening motivation: Svyable/super-materials, retention.py,
  commit dbdde33eb2f9d6db9fa0aa79ab98bed58a4a9c42.

-/

@[expose] public section

namespace ActivatedEscape

open Real Set Temperature
open scoped BigOperators Temperature

variable {ι η : Type} [Fintype ι] [Fintype η]

/-! ## A. Rate and finite piecewise survival -/

/-- Sum of independent activated escape rates at inverse temperature x.
Barrier and attempt rate are expressed in consistent energy/time units. -/
noncomputable def escapeRate (E ν : ι → ℝ) (x : ℝ) : ℝ :=
  ∑ j, ν j * Real.exp (-E j * x)

/-- Survival for a single constant-rate time interval. -/
noncomputable def survival (E ν : ι → ℝ) (x duration : ℝ) : ℝ :=
  Real.exp (-duration * escapeRate E ν x)

/-- Multiplicative survival on finitely many intervals, under the
piecewise independent memoryless screening rule. -/
noncomputable def scheduleSurvival (E ν : ι → ℝ) (x duration : η → ℝ) : ℝ :=
  ∏ i, survival E ν (x i) (duration i)

lemma escapeRate_nonneg (E ν : ι → ℝ) (hν : ∀ j, 0 ≤ ν j) (x : ℝ) :
    0 ≤ escapeRate E ν x :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hν j) (Real.exp_pos _).le

lemma survival_le_one (E ν : ι → ℝ) (hν : ∀ j, 0 ≤ ν j)
    (x duration : ℝ) (hd : 0 ≤ duration) :
    survival E ν x duration ≤ 1 := by
  rw [survival, ← Real.exp_zero]
  exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hd) (escapeRate_nonneg E ν hν x))

/-- Piecewise composition is exactly the exponential of accumulated hazard. -/
lemma scheduleSurvival_eq_exp (E ν : ι → ℝ) (x duration : η → ℝ) :
    scheduleSurvival E ν x duration =
      Real.exp (-(∑ i, duration i * escapeRate E ν (x i))) := by
  unfold scheduleSurvival survival
  rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
  exact congrArg Real.exp (Finset.sum_congr rfl fun i _ => by ring)

/-- Nonnegative attempt rates preserve convexity in inverse temperature. -/
lemma escapeRate_convex (E ν : ι → ℝ) (hν : ∀ j, 0 ≤ ν j) :
    ConvexOn ℝ univ (escapeRate E ν) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul, escapeRate, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have h := convexOn_exp.2 (mem_univ (-E j*x)) (mem_univ (-E j*y)) ha hb hab
  simp only [smul_eq_mul] at h
  have he : a*(-E j*x)+b*(-E j*y) = -E j*(a*x+b*y) := by ring
  rw [he] at h
  have hc := mul_le_mul_of_nonneg_left h (hν j)
  simpa only [mul_add, mul_left_comm, mul_assoc] using hc

/-! ## B. Weighted inverse-temperature certificate -/

/-- A finite weighted mean of inverse temperatures. -/
noncomputable def meanInverseTemperature (weight x : η → ℝ) : ℝ :=
  ∑ i, weight i * x i

lemma escapeRate_mean_le (E ν : ι → ℝ) (x weight : η → ℝ)
    (hν : ∀ j, 0 ≤ ν j) (hw : ∀ i, 0 ≤ weight i) (hw1 : ∑ i, weight i = 1) :
    escapeRate E ν (meanInverseTemperature weight x) ≤
      ∑ i, weight i * escapeRate E ν (x i) := by
  simpa only [smul_eq_mul, meanInverseTemperature] using
    (escapeRate_convex E ν hν).map_sum_le (t := Finset.univ)
      (w := weight) (p := x) (fun i _ => hw i) hw1 (fun _ _ => mem_univ _)

/-- A single genuine activated channel makes the total rate strictly convex. -/
lemma escapeRate_strictConvex (E ν : ι → ℝ) (hν : ∀ j, 0 ≤ ν j)
    (hactive : ∃ j, 0 < ν j ∧ E j ≠ 0) :
    StrictConvexOn ℝ univ (escapeRate E ν) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  simp only [smul_eq_mul, escapeRate, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hweak (j : ι) : ν j * exp (-E j*(a*x+b*y)) ≤
      a*(ν j*exp (-E j*x))+b*(ν j*exp (-E j*y)) := by
    have h := convexOn_exp.2 (mem_univ (-E j*x)) (mem_univ (-E j*y)) ha.le hb.le hab
    simp only [smul_eq_mul] at h
    have he : a*(-E j*x)+b*(-E j*y) = -E j*(a*x+b*y) := by ring
    rw [he] at h
    have hc := mul_le_mul_of_nonneg_left h (hν j)
    simpa only [mul_add, mul_left_comm, mul_assoc] using hc
  obtain ⟨j, hpos, hE⟩ := hactive
  apply Finset.sum_lt_sum (fun i _ => hweak i)
  refine ⟨j, Finset.mem_univ j, ?_⟩
  have hn : -E j*x ≠ -E j*y := by
    intro he
    exact hxy (mul_left_cancel₀ (neg_ne_zero.mpr hE) he)
  have h := strictConvexOn_exp.2 (mem_univ (-E j*x)) (mem_univ (-E j*y)) hn ha hb hab
  simp only [smul_eq_mul] at h
  have he : a*(-E j*x)+b*(-E j*y) = -E j*(a*x+b*y) := by ring
  rw [he] at h
  have hc := mul_lt_mul_of_pos_left h hpos
  simpa only [mul_add, mul_left_comm, mul_assoc] using hc

/-- Strict Jensen when two positive-duration intervals have different
inverse temperatures and some positively weighted barrier is nonzero. -/
lemma escapeRate_mean_lt (E ν : ι → ℝ) (x weight : η → ℝ)
    (hν : ∀ j, 0 ≤ ν j) (hw : ∀ i, 0 ≤ weight i) (hw1 : ∑ i, weight i = 1)
    (hactive : ∃ j, 0 < ν j ∧ E j ≠ 0)
    (hdiff : ∃ i j, 0 < weight i ∧ 0 < weight j ∧ x i ≠ x j) :
    escapeRate E ν (meanInverseTemperature weight x) <
      ∑ i, weight i * escapeRate E ν (x i) := by
  obtain ⟨i, j, hi, hj, hne⟩ := hdiff
  have h := (escapeRate_strictConvex E ν hν hactive).map_sum_lt_iff_of_nonneg
    (t := Finset.univ) (w := weight) (p := x) (fun i _ => hw i) hw1
    (fun _ _ => mem_univ _)
  simpa only [smul_eq_mul, meanInverseTemperature] using h.mpr
    ⟨i, Finset.mem_univ i, j, Finset.mem_univ j, hi.ne', hj.ne', hne⟩

/-- The duration-weighted mean of inverse temperature, at fixed total
duration, minimizes the accumulated hazard and maximizes survival. -/
lemma scheduleSurvival_le_constant (E ν : ι → ℝ) (x weight : η → ℝ)
    (duration : ℝ) (hd : 0 ≤ duration) (hν : ∀ j, 0 ≤ ν j)
    (hw : ∀ i, 0 ≤ weight i) (hw1 : ∑ i, weight i = 1) :
    scheduleSurvival E ν x (fun i => duration*weight i) ≤
      survival E ν (meanInverseTemperature weight x) duration := by
  rw [scheduleSurvival_eq_exp, survival]
  have he : (∑ i, duration * weight i * escapeRate E ν (x i)) =
      duration * ∑ i, weight i * escapeRate E ν (x i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he, ← neg_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (escapeRate_mean_le E ν x weight hν hw hw1) (neg_nonpos.mpr hd))

/-- Strict improvement over a nonconstant positive-duration schedule
if at least one active escape channel has a nonzero barrier. -/
lemma scheduleSurvival_lt_constant (E ν : ι → ℝ) (x weight : η → ℝ)
    (duration : ℝ) (hd : 0 < duration) (hν : ∀ j, 0 ≤ ν j)
    (hw : ∀ i, 0 ≤ weight i) (hw1 : ∑ i, weight i = 1)
    (hactive : ∃ j, 0 < ν j ∧ E j ≠ 0)
    (hdiff : ∃ i j, 0 < weight i ∧ 0 < weight j ∧ x i ≠ x j) :
    scheduleSurvival E ν x (fun i => duration*weight i) <
      survival E ν (meanInverseTemperature weight x) duration := by
  rw [scheduleSurvival_eq_exp, survival]
  have he : (∑ i, duration * weight i * escapeRate E ν (x i)) =
      duration * ∑ i, weight i * escapeRate E ν (x i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he, ← neg_mul]
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left
    (escapeRate_mean_lt E ν x weight hν hw hw1 hactive hdiff) (neg_lt_zero.mpr hd))

/-- If every barrier is zero then the total rate is independent of
temperature; nonconstant schedules alone cannot give a strict gain. -/
lemma escapeRate_zero_barriers (E ν : ι → ℝ) (hE : ∀ j, E j = 0) (x : ℝ) :
    escapeRate E ν x = ∑ j, ν j := by
  simp [escapeRate, hE]

/-- The zero-barrier boundary attains equality for every schedule. -/
lemma scheduleSurvival_zero_barriers_eq_constant (E ν : ι → ℝ)
    (hE : ∀ j, E j = 0) (x weight : η → ℝ) (duration : ℝ)
    (hw1 : ∑ i, weight i = 1) :
    scheduleSurvival E ν x (fun i => duration*weight i) =
      survival E ν (meanInverseTemperature weight x) duration := by
  rw [scheduleSurvival_eq_exp, survival]
  simp_rw [escapeRate_zero_barriers E ν hE]
  rw [← Finset.sum_mul, ← Finset.mul_sum, hw1, mul_one, neg_mul]

/-! ## C. Temperature convention and counterexample -/

/-- Physlib's inverse temperature gives the screening rate in the
same energy units as the Boltzmann constant. -/
noncomputable def escapeRateAtTemperature (kB : BoltzmannConstant)
    (E ν : ι → ℝ) (T : Temperature) : ℝ :=
  escapeRate E ν (T.β kB : ℝ)

lemma escapeRateAtTemperature_eq (kB : BoltzmannConstant) (E ν : ι → ℝ)
    (T : Temperature) :
    escapeRateAtTemperature kB E ν T =
      ∑ j, ν j * Real.exp (-E j * (1 / ((kB : ℝ) * (T : ℝ)))) := by
  simp [escapeRateAtTemperature, escapeRate, Temperature.β_toReal]

private lemma exact_exp_barrier (n : ℕ) :
    Real.exp (-(n : ℝ)*Real.log (4/3 : ℝ)) = (3/4 : ℝ)^n := by
  rw [neg_mul, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log (by norm_num : 0<(4/3 : ℝ)),
    ← inv_pow]
  norm_num

/-- Exact counterexample to replacing the weighted inverse-temperature
mean by a temperature mean. With thermal units kB=1, the two temperatures
are 2 and 6, their arithmetic mean is 4, and the positive barrier is
12 log(4/3). Average hazard is strictly *below* the constant-at-mean
temperature hazard, reversing the desired inequality. -/
lemma temperature_average_counterexample :
    let E := 12 * Real.log (4/3 : ℝ)
    0 < E ∧ (Real.exp (-E*(1/2)) + Real.exp (-E*(1/6))) / 2 <
      Real.exp (-E*(1/4)) := by
  dsimp only
  constructor
  · exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  · have h2 : -(12*Real.log (4/3 : ℝ))*(1/2)=-(6:ℝ)*Real.log (4/3) := by ring
    have h6 : -(12*Real.log (4/3 : ℝ))*(1/6)=-(2:ℝ)*Real.log (4/3) := by ring
    have h4 : -(12*Real.log (4/3 : ℝ))*(1/4)=-(3:ℝ)*Real.log (4/3) := by ring
    rw [h2,h6,h4]
    have ha := exact_exp_barrier 6
    have hb := exact_exp_barrier 2
    have hc := exact_exp_barrier 3
    norm_num at ha hb hc
    simp only [neg_mul]
    rw [ha, hb, hc]
    norm_num

end ActivatedEscape
