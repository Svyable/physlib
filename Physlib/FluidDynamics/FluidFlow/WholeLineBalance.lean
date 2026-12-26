/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.FluidDynamics.FluidFlow.IntervalBalance

/-!

# Inventory balance on the whole line

## i. Overview

Absolute integrability of the endpoint densities and of the space-time source
allows exhaustion of the spatial line. A uniform bound tending to zero on the
two boundary flux traces removes their time-integrated contribution.
No limit of derivatives or interchange of differentiation and integration
is needed.

## ii. Key results

- `FluidDynamics.wholeLine_inventory_balance`: exact integrated source balance
  on the whole line under integrable tails and vanishing flux traces.

## iii. Table of contents

- A. Exhaustion of the line
- B. Whole-line balance

## iv. References

* None.

-/

@[expose] public section

open MeasureTheory Set Function Filter
open scoped Topology

namespace FluidDynamics

noncomputable section

/-!

## A. Exhaustion of the line

-/

private def cutoff (n : ℕ) : Set ℝ := Ioc (-(n : ℝ)) (n : ℝ)

private lemma cutoff_mono : Monotone cutoff := by
  intro m n h
  have h' : (m : ℝ) ≤ n := by exact_mod_cast h
  exact Ioc_subset_Ioc (neg_le_neg h') h'

private lemma cutoff_iUnion : ⋃ n, cutoff n = univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  refine ⟨n, ?_, ?_⟩
  · linarith [neg_abs_le x]
  · exact (le_abs_self x).trans hn.le

private lemma tendsto_interval_cutoff {f : ℝ → ℝ} (hf : Integrable f) :
    Tendsto (fun n : ℕ => ∫ x in -(n : ℝ)..(n : ℝ), f x) atTop (𝓝 (∫ x, f x)) := by
  have h := tendsto_setIntegral_of_monotone (f := f)
    (fun n => measurableSet_Ioc : ∀ n, MeasurableSet (cutoff n)) cutoff_mono
    (hf.integrableOn : IntegrableOn f (⋃ n, cutoff n))
  have hu : (⋃ n : ℕ, Ioc (-(n : ℝ)) (n : ℝ)) = univ := cutoff_iUnion
  rw [hu, Measure.restrict_univ] at h
  apply h.congr
  intro n
  rw [intervalIntegral.integral_of_le (by have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n; linarith : -(n : ℝ) ≤ n)]

private lemma tendsto_source_cutoff {source : ℝ → ℝ → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁)
    (hf : Integrable (uncurry source) ((volume.restrict (Ioc t₀ t₁)).prod volume)) :
    Tendsto (fun n : ℕ => ∫ t in t₀..t₁, ∫ x in -(n : ℝ)..(n : ℝ), source t x)
      atTop (𝓝 (∫ t in t₀..t₁, ∫ x, source t x)) := by
  let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc t₀ t₁)).prod volume
  let S : ℕ → Set (ℝ × ℝ) := fun n => univ ×ˢ cutoff n
  have hm : Monotone S := by
    intro i j hij z hz
    exact ⟨hz.1, cutoff_mono hij hz.2⟩
  have hu : ⋃ n, S n = univ := by
    ext z
    simp only [mem_iUnion, mem_prod, mem_univ, true_and, iff_true, S]
    have hz : z.2 ∈ ⋃ n, cutoff n := by rw [cutoff_iUnion]; trivial
    exact mem_iUnion.mp hz
  have h := tendsto_setIntegral_of_monotone (μ := μ) (f := uncurry source)
    (fun n => MeasurableSet.univ.prod measurableSet_Ioc : ∀ n, MeasurableSet (S n))
    hm (hf.integrableOn : IntegrableOn (uncurry source) (⋃ n, S n) μ)
  rw [hu, Measure.restrict_univ] at h
  have he (n : ℕ) :
      (∫ z in S n, uncurry source z ∂μ) =
        ∫ t in t₀..t₁, ∫ x in -(n : ℝ)..(n : ℝ), source t x := by
    dsimp [S, μ]
    rw [← Measure.prod_restrict, Measure.restrict_univ,
      intervalIntegral.integral_of_le ht,
      integral_prod _]
    · simp only [cutoff, intervalIntegral.integral_of_le (by have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n; linarith : -(n : ℝ) ≤ n),
        uncurry_def]
    · have hi := hf.integrableOn (s := univ ×ˢ cutoff n)
      rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hi
  have hlim : (∫ z, uncurry source z ∂μ) =
      ∫ t in t₀..t₁, ∫ x, source t x := by
    simpa only [μ, intervalIntegral.integral_of_le ht, uncurry_def] using
      integral_prod (uncurry source) hf
  rw [hlim] at h
  exact h.congr he

/-!

## B. Whole-line balance

-/

variable {density flux densityRate fluxSlope source : ℝ → ℝ → ℝ}
variable {t₀ t₁ : ℝ}

/-- The whole-line inventory difference equals the time-integrated source. The endpoint
densities and the source are integrable on their full domains. A vanishing uniform
majorant for both spatial boundary traces is sufficient to impose zero net boundary
contribution in the exhaustion limit. -/
theorem wholeLine_inventory_balance (ht : t₀ ≤ t₁)
    (hDensity : Continuous (uncurry density)) (hFlux : Continuous (uncurry flux))
    (hDensityRate : Continuous (uncurry densityRate))
    (hFluxSlope : Continuous (uncurry fluxSlope))
    (hTimeDeriv : ∀ t ∈ Icc t₀ t₁, ∀ x,
      HasDerivAt (fun u => density u x) (densityRate t x) t)
    (hSpaceDeriv : ∀ t ∈ Icc t₀ t₁, ∀ x,
      HasDerivAt (flux t) (fluxSlope t x) x)
    (hLocal : ∀ t ∈ Icc t₀ t₁, ∀ x,
      densityRate t x + fluxSlope t x = source t x)
    (hInitial : Integrable (density t₀)) (hFinal : Integrable (density t₁))
    (hSource : Integrable (uncurry source) ((volume.restrict (Ioc t₀ t₁)).prod volume))
    {bound : ℕ → ℝ} (hBound : Tendsto bound atTop (𝓝 0))
    (hTrace : ∀ n : ℕ, ∀ t ∈ Icc t₀ t₁,
      ‖flux t (n : ℝ)‖ ≤ bound n ∧ ‖flux t (-(n : ℝ))‖ ≤ bound n) :
    ((∫ x, density t₁ x) - ∫ x, density t₀ x) =
      ∫ t in t₀..t₁, ∫ x, source t x := by
  have hscale : Tendsto (fun n => bound n * |t₁ - t₀|) atTop (𝓝 0) := by
    simpa only [zero_mul] using hBound.mul_const |t₁ - t₀|
  have hright : Tendsto (fun n : ℕ => ∫ t in t₀..t₁, flux t (n : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ hscale
    intro n
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t h
    have hm := uIoc_subset_uIcc h
    rw [uIcc_of_le ht] at hm
    exact (hTrace n t hm).1
  have hleft : Tendsto (fun n : ℕ => ∫ t in t₀..t₁, flux t (-(n : ℝ))) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ hscale
    intro n
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t h
    have hm := uIoc_subset_uIcc h
    rw [uIcc_of_le ht] at hm
    exact (hTrace n t hm).2
  have hfinite (n : ℕ) :=
    interval_inventory_balance (density := density) (flux := flux)
      (densityRate := densityRate) (fluxSlope := fluxSlope) (source := source)
      (a := -(n : ℝ)) (b := (n : ℝ)) ht (by have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n; linarith)
      hDensity hFlux hDensityRate hFluxSlope
      (fun t ht' x _ => hTimeDeriv t ht' x)
      (fun t ht' x _ => hSpaceDeriv t ht' x) (fun t ht' x _ => hLocal t ht' x)
  have h := ((tendsto_interval_cutoff hFinal).sub (tendsto_interval_cutoff hInitial)).add
    (hright.sub hleft)
  have he := tendsto_source_cutoff ht hSource
  have hh := tendsto_nhds_unique (h.congr (fun n => hfinite n)) he
  simpa only [sub_self, add_zero] using hh

end

end FluidDynamics
