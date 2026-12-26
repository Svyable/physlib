/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

/-!

# Integrated balance on a spatial interval

## i. Overview

A scalar density on a spatial interval obeying a local balance equation changes its
total inventory by the integrated source minus the integrated outward flux.
The local time and spatial derivatives are ordinary derivatives of the slices.
Joint continuity of the derivative fields gives integrability on the space-time
rectangle; Fubini and the fundamental theorem of calculus give the endpoint inventory
difference without assuming differentiation under the integral.

## ii. Key results

- `FluidDynamics.interval_inventory_balance`: exact integrated source and boundary balance
  on a finite space-time rectangle.
- `FluidDynamics.interval_inventory_conserved_iff`: conservation if and only if the
  integrated source equals the integrated outward boundary flux.

## iii. Table of contents

- A. Integrability on rectangles
- B. Integrated inventory balance

## iv. References

* None.

-/

@[expose] public section

open MeasureTheory Set Function

namespace FluidDynamics

noncomputable section

/-!

## A. Integrability on rectangles

-/

private lemma rectangleIntegrable {f : ℝ → ℝ → ℝ}
    (hf : Continuous (uncurry f)) (t₀ t₁ a b : ℝ) :
    IntegrableOn (uncurry f) (uIoc t₀ t₁ ×ˢ uIoc a b) := by
  refine (hf.continuousOn.integrableOn_compact
    ((isCompact_uIcc (a := t₀) (b := t₁)).prod (isCompact_uIcc (a := a) (b := b)))).mono_set ?_
  intro z hz
  exact ⟨uIoc_subset_uIcc hz.1, uIoc_subset_uIcc hz.2⟩

private lemma intervalIntegrable_rectangle_left {f : ℝ → ℝ → ℝ}
    (hf : Continuous (uncurry f)) {t₀ t₁ a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (fun t => ∫ x in a..b, f t x) volume t₀ t₁ := by
  have hi := rectangleIntegrable hf t₀ t₁ a b
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  rw [intervalIntegrable_iff, IntegrableOn]
  simpa only [intervalIntegral.integral_of_le hab, uIoc_of_le hab, uncurry_def]
    using hi.integral_prod_left

private lemma continuous_space_slice {f : ℝ → ℝ → ℝ} (hf : Continuous (uncurry f))
    (t : ℝ) : Continuous (f t) := by
  change Continuous ((uncurry f) ∘ fun x : ℝ => (t, x))
  exact hf.comp (by fun_prop)

private lemma continuous_time_slice {f : ℝ → ℝ → ℝ} (hf : Continuous (uncurry f))
    (x : ℝ) : Continuous (fun t => f t x) := by
  change Continuous ((uncurry f) ∘ fun t : ℝ => (t, x))
  exact hf.comp (by fun_prop)

/-!

## B. Integrated inventory balance

-/

variable {density flux densityRate fluxSlope source : ℝ → ℝ → ℝ}
variable {t₀ t₁ a b : ℝ}

/-- On an ordered space-time rectangle, the change of total inventory plus net outward
boundary flux equals the integrated source. All integrals are actual interval integrals. -/
theorem interval_inventory_balance (ht : t₀ ≤ t₁) (hx : a ≤ b)
    (hDensity : Continuous (uncurry density)) (hFlux : Continuous (uncurry flux))
    (hDensityRate : Continuous (uncurry densityRate))
    (hFluxSlope : Continuous (uncurry fluxSlope))
    (hTimeDeriv : ∀ t ∈ Icc t₀ t₁, ∀ x ∈ Icc a b,
      HasDerivAt (fun u => density u x) (densityRate t x) t)
    (hSpaceDeriv : ∀ t ∈ Icc t₀ t₁, ∀ x ∈ Icc a b,
      HasDerivAt (flux t) (fluxSlope t x) x)
    (hLocal : ∀ t ∈ Icc t₀ t₁, ∀ x ∈ Icc a b,
      densityRate t x + fluxSlope t x = source t x) :
    ((∫ x in a..b, density t₁ x) - ∫ x in a..b, density t₀ x) +
      ((∫ t in t₀..t₁, flux t b) - ∫ t in t₀..t₁, flux t a) =
        ∫ t in t₀..t₁, ∫ x in a..b, source t x := by
  have hsum : (∫ t in t₀..t₁, ∫ x in a..b, densityRate t x + fluxSlope t x) =
      (∫ t in t₀..t₁, ∫ x in a..b, densityRate t x) +
        ∫ t in t₀..t₁, ∫ x in a..b, fluxSlope t x := by
    calc
      _ = ∫ t in t₀..t₁, (∫ x in a..b, densityRate t x) +
          (∫ x in a..b, fluxSlope t x) := by
        apply intervalIntegral.integral_congr
        intro t _
        exact intervalIntegral.integral_add
          ((continuous_space_slice hDensityRate t).intervalIntegrable _ _)
          ((continuous_space_slice hFluxSlope t).intervalIntegrable _ _)
      _ = _ := intervalIntegral.integral_add (intervalIntegrable_rectangle_left hDensityRate hx)
        (intervalIntegrable_rectangle_left hFluxSlope hx)
  have hsource : (∫ t in t₀..t₁, ∫ x in a..b, densityRate t x + fluxSlope t x) =
      ∫ t in t₀..t₁, ∫ x in a..b, source t x := by
    apply intervalIntegral.integral_congr
    intro t ht'
    apply intervalIntegral.integral_congr
    intro x hx'
    exact hLocal t (by simpa only [uIcc_of_le ht] using ht')
      x (by simpa only [uIcc_of_le hx] using hx')
  have hinventory : (∫ t in t₀..t₁, ∫ x in a..b, densityRate t x) =
      (∫ x in a..b, density t₁ x) - ∫ x in a..b, density t₀ x := by
    rw [intervalIntegral_intervalIntegral_swap (rectangleIntegrable hDensityRate _ _ _ _)]
    calc
      _ = ∫ x in a..b, density t₁ x - density t₀ x := by
        apply intervalIntegral.integral_congr
        intro x hx'
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        · intro t ht'
          exact hTimeDeriv t (by simpa only [uIcc_of_le ht] using ht')
            x (by simpa only [uIcc_of_le hx] using hx')
        · exact (continuous_time_slice hDensityRate x).intervalIntegrable _ _
      _ = _ := intervalIntegral.integral_sub
        ((continuous_space_slice hDensity _).intervalIntegrable _ _)
        ((continuous_space_slice hDensity _).intervalIntegrable _ _)
  have hboundary : (∫ t in t₀..t₁, ∫ x in a..b, fluxSlope t x) =
      (∫ t in t₀..t₁, flux t b) - ∫ t in t₀..t₁, flux t a := by
    calc
      _ = ∫ t in t₀..t₁, flux t b - flux t a := by
        apply intervalIntegral.integral_congr
        intro t ht'
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        · intro x hx'
          exact hSpaceDeriv t (by simpa only [uIcc_of_le ht] using ht')
            x (by simpa only [uIcc_of_le hx] using hx')
        · exact (continuous_space_slice hFluxSlope t).intervalIntegrable _ _
      _ = _ := intervalIntegral.integral_sub
        ((continuous_time_slice hFlux _).intervalIntegrable _ _)
        ((continuous_time_slice hFlux _).intervalIntegrable _ _)
  linarith only [hsum, hsource, hinventory, hboundary]

/-- The inventory is conserved exactly when the integrated source equals the net outward
flux integrated over the same time interval. -/
theorem interval_inventory_conserved_iff (ht : t₀ ≤ t₁) (hx : a ≤ b)
    (hDensity : Continuous (uncurry density)) (hFlux : Continuous (uncurry flux))
    (hDensityRate : Continuous (uncurry densityRate))
    (hFluxSlope : Continuous (uncurry fluxSlope))
    (hTimeDeriv : ∀ t ∈ Icc t₀ t₁, ∀ x ∈ Icc a b,
      HasDerivAt (fun u => density u x) (densityRate t x) t)
    (hSpaceDeriv : ∀ t ∈ Icc t₀ t₁, ∀ x ∈ Icc a b,
      HasDerivAt (flux t) (fluxSlope t x) x)
    (hLocal : ∀ t ∈ Icc t₀ t₁, ∀ x ∈ Icc a b,
      densityRate t x + fluxSlope t x = source t x) :
    (∫ x in a..b, density t₁ x) = (∫ x in a..b, density t₀ x) ↔
      (∫ t in t₀..t₁, ∫ x in a..b, source t x) =
        (∫ t in t₀..t₁, flux t b) - ∫ t in t₀..t₁, flux t a := by
  have h := interval_inventory_balance ht hx hDensity hFlux hDensityRate hFluxSlope
    hTimeDeriv hSpaceDeriv hLocal
  constructor <;> intro he <;> linarith only [h, he]

end

end FluidDynamics
