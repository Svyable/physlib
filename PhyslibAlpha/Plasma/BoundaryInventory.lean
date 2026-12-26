/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.FreeStreaming
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!

# Particle inventory across a boundary

A balance for the particles in a region at two observation times and a separate loss
count for an absorbing boundary.

## i. Overview

Count particles by a measure on initial phase points. For a step `T` and region `s`,
the final occupants started in `T ⁻¹' s`. Those initially outside who finish inside
supply the incoming mass. Those initially inside who finish outside supply the outgoing
mass. Writing the balance with addition avoids subtracting infinite quantities.

For a volume-preserving step with a measurable left inverse, we express the final
inventory as an integral of the transported density. We apply this to periodic free
streaming. An absorbing wall instead removes a particle on its first exit, so even a
particle that returns before the observation time is counted as lost.

## ii. Key results

- `inventory_balance` counts incoming and outgoing mass for a measurable step.
- `transport_balance` relates the transported density to the same crossing sets.
- `FreeStreaming.inventory_balance` gives the balance for periodic streaming.
- `absorbing_balance` partitions the initial occupants by survival.

## iii. Table of contents

- A. Endpoint observations
- B. Absorbing boundaries

## iv. References

* D. R. Nicholson, Introduction to Plasma Theory. [ref: nicholson_1983]
-/

@[expose] public section

namespace Plasma

open MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {s : Set X}

/-!

## A. Endpoint observations

-/

/-- Final inventory plus departures equals initial inventory plus arrivals.
Neither injectivity nor conservation of phase volume is needed for this count. -/
lemma inventory_balance (μ : Measure X) {T : X → X} (hT : Measurable T)
    (hs : MeasurableSet s) :
    μ (T ⁻¹' s) + μ (s \ (T ⁻¹' s)) = μ s + μ ((T ⁻¹' s) \ s) := by
  have h := hs.preimage hT
  calc
    _ = μ ((T ⁻¹' s) ∩ s) + μ ((T ⁻¹' s) \ s) + μ (s \ (T ⁻¹' s)) := by
      rw [measure_inter_add_sdiff _ hs]
    _ = _ := by
      rw [inter_comm, add_right_comm, measure_inter_add_sdiff _ h]

/-- The Eulerian density integral equals the initial mass of the final occupants. -/
lemma transported_inventory {μ : Measure X} {T U : X → X}
    (hT : MeasurePreserving T μ μ) (hU : Measurable U) (hinv : Function.LeftInverse U T)
    {f : X → ℝ≥0∞} (hf : Measurable f) (hs : MeasurableSet s) :
    (∫⁻ x in s, f (U x) ∂μ) = (μ.withDensity f) (T ⁻¹' s) := by
  rw [withDensity_apply f (hs.preimage hT.measurable)]
  have h (x : X) : U (T x) = x := hinv x
  simpa only [Function.comp_apply, h] using
    (hT.setLIntegral_comp_preimage hs (hf.comp hU)).symm

/-- Inventory balance with backward transport on the left and initial weights
on each crossing set. -/
lemma transport_balance {μ : Measure X} {T U : X → X}
    (hT : MeasurePreserving T μ μ) (hU : Measurable U) (hinv : Function.LeftInverse U T)
    {f : X → ℝ≥0∞} (hf : Measurable f) (hs : MeasurableSet s) :
    (∫⁻ x in s, f (U x) ∂μ) + (μ.withDensity f) (s \ (T ⁻¹' s)) =
      (∫⁻ x in s, f x ∂μ) + (μ.withDensity f) ((T ⁻¹' s) \ s) := by
  rw [transported_inventory hT hU hinv hf hs, ← withDensity_apply f hs]
  exact inventory_balance _ hT.measurable hs

namespace FreeStreaming

/-- Angular windows can gain and lose particles even when the total is conserved. -/
lemma inventory_balance (t : ℝ) (μ : Measure ℝ) [SFinite μ]
    {f : ℝ × UnitAddCircle → ℝ≥0∞} (hf : Measurable f)
    {A : Set (ℝ × UnitAddCircle)} (hA : MeasurableSet A) :
    (∫⁻ p in A, f (flow (-t) p) ∂(μ.prod volume)) +
        ((μ.prod volume).withDensity f) (A \ (flow t ⁻¹' A)) =
      (∫⁻ p in A, f p ∂(μ.prod volume)) +
        ((μ.prod volume).withDensity f) ((flow t ⁻¹' A) \ A) := by
  refine transport_balance (measurePreserving_flow t μ)
    (measurePreserving_flow (-t) μ).measurable ?_ hf hA
  rintro ⟨v, θ⟩
  simp [flow, neg_mul, AddCircle.coe_neg]

end FreeStreaming

/-!

## B. Absorbing boundaries

-/

/-- Initial occupants observed outside at least once during the observation set `I`. -/
def escaped (F : ℝ → X → X) (I : Set ℝ) (s : Set X) : Set X :=
  {x | x ∈ s ∧ ∃ t ∈ I, F t x ∉ s}

/-- With absorption, each initial point contributes once, even after repeated crossings. -/
lemma absorbing_balance (μ : Measure X) (F : ℝ → X → X) (I : Set ℝ)
    (he : MeasurableSet (escaped F I s)) :
    μ {x | x ∈ s ∧ ∀ t ∈ I, F t x ∈ s} + μ (escaped F I s) = μ s := by
  have hsub : escaped F I s ⊆ s := fun _ hx => hx.1
  have hsurv : {x | x ∈ s ∧ ∀ t ∈ I, F t x ∈ s} = s \ escaped F I s := by
    ext x
    by_cases hx : x ∈ s <;> simp [escaped, hx]
  rw [hsurv]
  simpa only [inter_eq_self_of_subset_right hsub] using
    (measure_sdiff_add_inter (μ := μ) s he)

end Plasma
