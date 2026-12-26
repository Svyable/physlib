/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.Stellarator
public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Topology.Instances.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-!

# Collisionless free streaming on a periodic section

A continuous distribution fixed by one nonzero sampling interval is angularly uniform.

## i. Overview

Use velocity in turns per unit time and position in turns modulo one. During free
streaming each particle keeps its velocity. The resulting phase flow preserves the
product of any s-finite velocity measure with uniform angular measure. Transport by
the inverse flow therefore preserves total particle number.

At one fixed velocity the sampled motion can coincide with a figure-eight stellarator
circuit. This identifies the two angular maps only. It assumes no force law for a
particle in a stellarator. At a resonant velocity, sampling alone can miss angular
structure. Separate continuity in angle and velocity rules this out for an ensemble
invariant at every velocity, even at zero velocity.

## ii. Key results

- `measurePreserving_flow` proves phase volume preservation.
- `particleNumber_eq` conserves the integral of a nonnegative distribution.
- `stationary_iff` characterizes all separately continuous sampled equilibria.

## iii. Table of contents

- A. Collisionless transport
- B. Sampling and angular uniformity

## iv. References

* D. R. Nicholson, Introduction to Plasma Theory. [ref: nicholson_1983]
* L. Spitzer, Jr., The Stellarator Concept. [ref: spitzer1958stellarator]
-/

@[expose] public section

namespace Plasma.FreeStreaming

open MeasureTheory
open scoped ENNReal

/-!

## A. Collisionless transport

-/

/-- Advance a phase point at constant velocity on a circle of circumference one. -/
noncomputable def flow (t : ℝ) (p : ℝ × UnitAddCircle) : ℝ × UnitAddCircle :=
  (p.1, p.2 + ((t * p.1 : ℝ) : UnitAddCircle))

/-- Translation on each velocity slice preserves phase volume for any s-finite
velocity measure, including discrete velocity quadratures. -/
lemma measurePreserving_flow (t : ℝ) (μ : Measure ℝ) [SFinite μ] :
    MeasurePreserving (flow t) (μ.prod volume) (μ.prod volume) := by
  refine (MeasurePreserving.id μ).skew_product
    (g := fun v θ => θ + ((t * v : ℝ) : UnitAddCircle)) ?_ ?_
  · have hc : Continuous (fun p : ℝ × UnitAddCircle =>
        p.2 + ((t * p.1 : ℝ) : UnitAddCircle)) :=
      continuous_snd.add ((AddCircle.continuous_mk' (1 : ℝ)).comp
        (continuous_const.mul continuous_fst))
    exact hc.measurable
  · exact ae_of_all _ fun v => (measurePreserving_add_right volume
      ((t * v : ℝ) : UnitAddCircle)).map_eq

/-- A distribution transported from its initial data by tracing characteristics
backwards preserves its particle number, including for infinite mass. -/
lemma particleNumber_eq (t : ℝ) (μ : Measure ℝ) [SFinite μ]
    {f : ℝ × UnitAddCircle → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f (flow (-t) p) ∂(μ.prod volume) = ∫⁻ p, f p ∂(μ.prod volume) :=
  (measurePreserving_flow (-t) μ).lintegral_comp hf

/-!

## B. Sampling and angular uniformity

-/

/-- Match one sampling interval to the angular advance of the two reflections. -/
lemma flow_eq_circuit {t : ℝ} (ht : t ≠ 0) (α : ℝ) (θ : UnitAddCircle) :
    (flow t (4 * α / t, θ)).2 = Stellarator.circuit α θ := by
  change θ + ((t * (4 * α / t) : ℝ) : UnitAddCircle) = _
  rw [mul_div_cancel₀ _ ht, Stellarator.circuit_eq, ← AddCircle.coe_nsmul, nsmul_eq_mul]
  norm_num

/-- Invariance at one nonzero time forces angular uniformity on every velocity
slice. Continuity in velocity extends the irrational case to all resonances. -/
lemma stationary_iff {t : ℝ} (ht : t ≠ 0) {f : ℝ → UnitAddCircle → ℝ}
    (hv : ∀ θ, Continuous (fun v => f v θ)) (hθ : ∀ v, Continuous (f v)) :
    (∀ v θ, f v (flow t (v, θ)).2 = f v θ) ↔ ∀ v θ, f v θ = f v 0 := by
  constructor
  · intro hinv v θ
    let w : ℝ → ℝ := fun α => 4 * α / t
    have hw : Continuous w := by
      unfold w
      fun_prop
    have hc : IsClosed {α : ℝ | f (w α) θ = f (w α) 0} :=
      isClosed_eq ((hv θ).comp hw) ((hv 0).comp hw)
    have hs : {α : ℝ | Irrational α} ⊆ {α | f (w α) θ = f (w α) 0} := by
      intro α hα
      have hrot (x : UnitAddCircle) : f (w α) (Stellarator.circuit α x) = f (w α) x := by
        rw [← flow_eq_circuit ht]
        exact hinv (w α) x
      exact congrFun (Stellarator.invariant_eq_const hα (hθ (w α)) hrot) θ
    have he : f (w (v * t / 4)) θ = f (w (v * t / 4)) 0 :=
      closure_minimal hs hc (dense_irrational (v * t / 4))
    have hwv : w (v * t / 4) = v := by
      unfold w
      field_simp
    rwa [hwv] at he
  · exact fun h v θ => (h v _).trans (h v θ).symm

end Plasma.FreeStreaming
