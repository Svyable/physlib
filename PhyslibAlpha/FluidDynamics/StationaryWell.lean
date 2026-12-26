/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!

# A self consistent trapped equilibrium

A cut off energy profile selects a unique positive well depth for each positive coupling.

## i. Overview

Use the single cosine field law with magnetic potential minus A times cosine.
Write s for positive square root of A. The density is the squared positive part
of minus particle energy divided by A, with fixed peak density one. Its support
lies below zero energy, strictly inside the trapped region. The cosine moment
is evaluated in coordinates (z,u) with physical velocity s times u, including
the Jacobian s. The reference box covers a period and all occupied velocities.
The construction solves the stationary problem within this family. It does not
show dynamical selection from arbitrary initial conditions.

## ii. Key results

- `FluidDynamics.StationaryWell.vlasov` verifies stationary transport across the cutoff.
- `FluidDynamics.StationaryWell.unique_scale` solves the nonlinear field equation.

## iii. Table of contents

- A. Energy cutoff
- B. Self consistency

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition,
  for collisionless transport. [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public noncomputable section

namespace FluidDynamics.StationaryWell

open Real Set MeasureTheory Filter
open scoped Topology

/-!

## A. Energy cutoff

-/

/-- Squared positive part. -/
def cutoff (x : ℝ) : ℝ := (max x 0) ^ 2

private lemma cut_deriv (x : ℝ) : HasDerivAt cutoff (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [max_eq_right h.le, mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with y hy
    simp [cutoff, max_eq_right hy.le]
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have ht : Continuous (fun t : ℝ => max t 0) := by fun_prop
    have hl := ht.continuousWithinAt (s := {0}ᶜ) (x := 0)
    simp only [ContinuousWithinAt, max_self] at hl
    apply hl.congr'
    filter_upwards with t
    simp only [cutoff, max_self, zero_pow (by decide : 2 ≠ 0), zero_add, sub_zero, smul_eq_mul]
    rcases le_or_gt t 0 with h | h
    · simp [max_eq_right h]
    rw [max_eq_left h.le]
    field_simp
  · rw [max_eq_left h.le]
    refine (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).congr_deriv
      (show 1 * x + x * 1 = 2 * x by ring)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h] with y hy
    simp [cutoff, max_eq_left hy.le, sq]

/-- Distribution in physical phase coordinates. -/
def density (s z v : ℝ) : ℝ := cutoff (cos z - v * v / (2 * s ^ 2))

/-- The stationary Vlasov equation holds even at zero particle energy. -/
lemma vlasov {s : ℝ} (hs : 0 < s) (z v : ℝ) :
    v * deriv (fun x => density s x v) z - s ^ 2 * sin z * deriv (density s z) v = 0 := by
  let E := cos z - v * v / (2 * s ^ 2)
  have hz := (cut_deriv E).comp z ((hasDerivAt_cos z).sub_const (v * v / (2 * s ^ 2)))
  have hv := (cut_deriv E).comp v
    ((((hasDerivAt_id' v).mul (hasDerivAt_id' v)).div_const (2 * s ^ 2)).const_sub (cos z))
  change v * deriv (cutoff ∘ fun x => cos x - v * v / (2 * s ^ 2)) z -
    s ^ 2 * sin z * deriv (cutoff ∘ fun x => cos z - x * x / (2 * s ^ 2)) v = 0
  simp only [Pi.mul_apply] at hv
  rw [hz.deriv, hv.deriv]
  field_simp
  ring

/-- Occupied velocities in the reference frame have magnitude below two. -/
lemma support {z u : ℝ} (h : density 1 z u ≠ 0) : 0 < cos z ∧ |u| < 2 := by
  have hp : 0 < cos z - u * u / 2 := by
    by_contra! hn
    exact h (by simp [density, cutoff, max_eq_right hn])
  constructor
  · nlinarith [sq_nonneg u]
  rw [abs_lt]
  constructor <;> nlinarith [cos_le_one z]

/-!

## B. Self consistency

-/

/-- One spatial period and the occupied reference velocities. -/
def box : Set (ℝ × ℝ) := Icc (-π) π ×ˢ Icc (-2) 2

/-- Cosine moment with physical velocity s times reference velocity. -/
def source (s : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ in box, s * (cos p.1 * density s p.1 (s * p.2))

/-- The unit well has strictly positive cosine moment. -/
lemma positive : 0 < source 1 := by
  let f (p : ℝ × ℝ) := cos p.1 * density 1 p.1 p.2
  have hc : Continuous f := by unfold f density cutoff; fun_prop
  have hi : IntegrableOn f box :=
    hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hn : 0 ≤ᵐ[volume.restrict box] f := by
    filter_upwards with p
    change 0 ≤ cos p.1 * density 1 p.1 p.2
    by_cases h : density 1 p.1 p.2 = 0
    · simp [h]
    exact mul_nonneg (support h).1.le (sq_nonneg _)
  simp only [source, one_mul]
  apply (integral_pos_iff_support_of_nonneg_ae hn hi).2
  have hz : f (0, 0) ≠ 0 := by norm_num [f, density, cutoff]
  have hu : Function.support f ∈ 𝓝 ((0, 0) : ℝ × ℝ) :=
    hc.continuousAt.eventually_ne hz
  have hb : box ∈ 𝓝 ((0, 0) : ℝ × ℝ) :=
    prod_mem_nhds (Icc_mem_nhds (neg_lt_zero.mpr pi_pos) pi_pos)
      (Icc_mem_nhds (by norm_num) (by norm_num))
  rw [Measure.restrict_apply' (show MeasurableSet box from
    measurableSet_Icc.prod measurableSet_Icc)]
  exact Measure.measure_pos_of_mem_nhds _ (inter_mem hu hb)

/-- At fixed peak density the cosine source scales as the square root of depth. -/
lemma scale {s : ℝ} (hs : 0 < s) : source s = s * source 1 := by
  simp only [source, one_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  unfold density
  rw [show s * p.2 * (s * p.2) / (2 * s ^ 2) = p.2 * p.2 / (2 * 1 ^ 2) by
    field_simp]

/-- Exactly one positive scale solves the field equation at each positive coupling. -/
lemma unique_scale {κ : ℝ} (hk : 0 < κ) :
    ∃! s : ℝ, 0 < s ∧ s ^ 2 = κ * source s := by
  refine ⟨κ * source 1, ⟨mul_pos hk positive, ?_⟩, ?_⟩
  · rw [scale (mul_pos hk positive)]
    ring
  rintro s ⟨hs, he⟩
  rw [scale hs] at he
  apply mul_left_cancel₀ hs.ne'
  linarith

end FluidDynamics.StationaryWell
