/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith

/-!

# Trapping feedback from characteristic transport

A moving separatrix samples the velocity current of a transported distribution.

## i. Overview

Consider a single cosine component of a magnetic well with unit magnetic moment.
The well depth is coupled to the cosine moment of the particle distribution.
The distribution at time t is the pushforward of a fixed label measure by the
characteristics. Differentiating in label coordinates avoids differentiating a
possibly singular distribution. This is a reduced mean field Vlasov model.
The cosine field law is an input and is not derived from Maxwell equations.

## ii. Key results

- `FluidDynamics.MirrorFeedback.feedback` derives the trapping margin rate.
- `FluidDynamics.MirrorFeedback.opposite` exhibits opposite currents inside one well.

## iii. Table of contents

- A. Nonlinear transport
- B. Velocity reversal

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition,
  for the Vlasov characteristic equations. [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public noncomputable section

namespace FluidDynamics.MirrorFeedback

open MeasureTheory Real Filter Set
open scoped Topology

/-!

## A. Nonlinear transport

-/

variable {ι : Type*} [MeasurableSpace ι]

/-- Single harmonic mean field evaluated on transported labels. -/
def field (μ : Measure ι) (κ : ℝ) (z : ℝ → ι → ℝ) (t : ℝ) : ℝ :=
  κ * ∫ i, cos (z t i) ∂μ

/-- The signed current of a label in the growing cosine component. -/
def current (z v : ℝ) : ℝ := -sin z * v

/-- Positive margin means energy below the instantaneous crest. -/
def margin (A z v : ℝ) : ℝ := A * (1 + cos z) - v * v / 2

/-- Characteristic acceleration cancels the advective derivative of potential energy. -/
lemma along {A z v : ℝ → ℝ} {t r : ℝ} (ha : HasDerivAt A r t)
    (hz : HasDerivAt z (v t) t) (hv : HasDerivAt v (-(A t) * sin (z t)) t) :
    HasDerivAt (fun s => margin (A s) (z s) (v s)) (r * (1 + cos (z t))) t := by
  refine ((ha.mul (hz.cos.const_add 1)).sub ((hv.mul hv).div_const 2)).congr_deriv ?_
  ring

/-- Nonlinear feedback for each characteristic, with an integrable local speed
envelope. Both the force and the moving energy threshold use the transported field. -/
lemma feedback (μ : Measure ι) [IsFiniteMeasure μ] (κ : ℝ) (z v : ℝ → ι → ℝ)
    {t : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t) (hz : ∀ r ∈ s, Measurable (z r))
    (hv : Measurable (v t)) {M : ι → ℝ} (hm : Integrable M μ)
    (hb : ∀ i, ∀ r ∈ s, |v r i| ≤ M i)
    (hx : ∀ i, ∀ r ∈ s, HasDerivAt (fun u => z u i) (v r i) r)
    (ha : ∀ i, HasDerivAt (fun u => v u i) (-(field μ κ z t) * sin (z t i)) t)
    (j : ι) :
    HasDerivAt (fun u => margin (field μ κ z u) (z u j) (v u j))
      ((κ * ∫ i, current (z t i) (v t i) ∂μ) * (1 + cos (z t j))) t := by
  have ht := mem_of_mem_nhds hs
  have hi : Integrable (fun i => cos (z t i)) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (hz t ht).cos.aestronglyMeasurable (Eventually.of_forall fun i => ?_)
    rw [Real.norm_eq_abs]
    exact abs_cos_le_one _
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r i => cos (z r i)) (F' := fun r i => current (z r i) (v r i)) hs
    (Eventually.mono hs fun r hr => (hz r hr).cos.aestronglyMeasurable) hi
    (((hz t ht).sin.neg.mul hv).aestronglyMeasurable)
    (Eventually.of_forall fun i r hr => by
      rw [Real.norm_eq_abs, current, abs_mul, abs_neg]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans (hb i r hr))
    hm (Eventually.of_forall fun i r hr => (hx i r hr).cos)
  exact along (A := field μ κ z) (v := fun u => v u j) (hd.2.const_mul κ)
    (hx j t ht) (ha j)

/-!

## B. Velocity reversal

-/

/-- At the same position, equal positive trapping margins can give strictly
opposite feedback. Even fixing the energy does not select a saturation law. -/
lemma opposite :
    let z := π / 3
    let A := 2 * cos z
    0 < margin A z 1 ∧ margin A z 1 = margin A z (-1) ∧
      current z 1 < 0 ∧ 0 < current z (-1) := by
  intro z A
  have h : 0 < sin z := sin_pos_of_pos_of_lt_pi (by unfold z; positivity)
    (by unfold z; linarith [pi_pos])
  have he : A = 1 := by unfold A z; rw [cos_pi_div_three]; norm_num
  rw [he]
  unfold current margin
  rw [show cos z = 1 / 2 from cos_pi_div_three]
  exact ⟨by norm_num, by norm_num, by linarith, by linarith⟩

end FluidDynamics.MirrorFeedback
