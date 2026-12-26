/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!

# Quadratic correction to kinetic mirror growth

The second coefficient samples the entire parallel velocity density.

## i. Overview

For unit parallel wave number the fractional mirror threshold excess equals
the paired velocity average of g² divided by g² plus v². We represent the even
density by its value c at zero minus v² times an integrable profile q.
The density need only satisfy this representation almost everywhere.
We split off the resonant contribution before taking limits.

## ii. Key results

- `FluidDynamics.SecondOrderMirror.split` isolates the exact remainder.
- `FluidDynamics.SecondOrderMirror.inverse_limit` computes the growth correction.

## iii. Table of contents

- A. Velocity integral
- B. Growth rate

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition,
  for kinetic plasma waves. [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public noncomputable section

namespace FluidDynamics.SecondOrderMirror

open MeasureTheory Filter Real
open scoped Topology

/-!

## A. Velocity integral

-/

/-- Complement of the in phase response for a normalized density. -/
def deficit (ρ : ℝ → ℝ) (g : ℝ) : ℝ := ∫ v, ρ v * (g ^ 2 / (g ^ 2 + v ^ 2))

/-- The nonresonant coefficient at finite growth. -/
def tail (q : ℝ → ℝ) (g : ℝ) : ℝ := ∫ v, q v * (v ^ 2 / (g ^ 2 + v ^ 2))

variable {ρ q : ℝ → ℝ} {c : ℝ}

private lemma major (q : ℝ → ℝ) (g v : ℝ) :
    ‖q v * (v ^ 2 / (g ^ 2 + v ^ 2))‖ ≤ ‖q v‖ := by
  rw [norm_mul, Real.norm_eq_abs (v ^ 2 / _), abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (norm_nonneg _) (div_le_one_of_le₀ (by nlinarith) (by positivity))

/-- Exact subtraction of the constant density contribution. -/
lemma split (hr : ∀ᵐ v, ρ v = c - v ^ 2 * q v) (hq : Integrable q)
    {g : ℝ} (hg : 0 < g) :
    deficit ρ g = c * π * g - g ^ 2 * tail q g := by
  have hi : Integrable (fun v => q v * (v ^ 2 / (g ^ 2 + v ^ 2))) := by
    exact Integrable.mono' hq.norm (hq.aestronglyMeasurable.mul
      (show Measurable (fun v : ℝ => v ^ 2 / (g ^ 2 + v ^ 2)) by
        fun_prop).aestronglyMeasurable) (Eventually.of_forall (major q g))
  have he : deficit ρ g = ∫ v : ℝ,
      c * (1 + (g⁻¹ * v) ^ 2)⁻¹ - g ^ 2 * (q v * (v ^ 2 / (g ^ 2 + v ^ 2))) := by
    apply integral_congr_ae
    filter_upwards [hr] with v hv
    rw [hv]
    have hp : 0 < g ^ 2 + v ^ 2 := by positivity
    field_simp
  rw [he, integral_sub ((integrable_inv_one_add_mul_sq (inv_ne_zero hg.ne')).const_mul c)
    (hi.const_mul _), integral_const_mul, integral_univ_inv_one_add_mul_sq,
    abs_of_pos (inv_pos.mpr hg), div_inv_eq_mul, integral_const_mul, tail, mul_assoc]

/-- The remaining velocity integral converges even for signed profiles. -/
lemma tail_limit (hq : Integrable q) : Tendsto (tail q) (𝓝 0) (𝓝 (∫ v, q v)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun v => ‖q v‖) ?_
    (Eventually.of_forall fun g => Eventually.of_forall (major q g)) hq.norm ?_
  · filter_upwards with g
    exact hq.aestronglyMeasurable.mul (show Measurable
      (fun v : ℝ => v ^ 2 / (g ^ 2 + v ^ 2)) by fun_prop).aestronglyMeasurable
  · have hz : ∀ᵐ v : ℝ, v ≠ 0 := by simp [ae_iff]
    filter_upwards [hz] with v hv
    have hc : ContinuousAt (fun g : ℝ => q v * (v ^ 2 / (g ^ 2 + v ^ 2))) 0 := by
      fun_prop (disch := positivity)
    simpa [hv] using hc.tendsto

/-!

## B. Growth rate

-/

/-- For any positive rates tending to zero, the error of the linear prediction
divided by the squared excess tends to the integrated profile divided by (cπ)³. -/
lemma inverse_limit (hr : ∀ᵐ v, ρ v = c - v ^ 2 * q v) (hq : Integrable q)
    (hc : 0 < c) {g d : ℕ → ℝ} (hg : ∀ n, 0 < g n) (ht : Tendsto g atTop (𝓝 0))
    (he : ∀ n, deficit ρ (g n) = d n) :
    Tendsto (fun n => (g n - d n / (c * π)) / d n ^ 2) atTop
      (𝓝 ((∫ v, q v) / (c * π) ^ 3)) := by
  have h := (tail_limit hq).comp ht
  have hp := mul_pos hc pi_pos
  have hs : Tendsto (fun n => c * π - g n * tail q (g n)) atTop (𝓝 (c * π)) := by
    simpa using (ht.mul h).const_sub (c * π)
  have hl := h.div ((hs.pow 2).const_mul (c * π)) (by positivity)
  rw [show c * π * (c * π) ^ 2 = (c * π) ^ 3 by ring] at hl
  apply hl.congr'
  filter_upwards [hs.eventually (lt_mem_nhds hp)] with n hn
  have hd : d n = g n * (c * π - g n * tail q (g n)) := by
    rw [← he, split hr hq (hg n)]
    ring
  rw [hd]
  change tail q (g n) / _ = _
  have := hg n
  field_simp
  ring

end FluidDynamics.SecondOrderMirror
