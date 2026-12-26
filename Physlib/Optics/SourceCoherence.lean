/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.Optics.SpatialAliasing
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Coherence of an extended source

Unit visibility modulus is equivalent to constant phase modulo whole turns almost everywhere.

## i. Overview

Normalize a nonzero brightness measure to a probability measure. The phase may
vary measurably across the source. The mean squared chord distance from the mean
phasor is exactly the deficit in squared visibility. The result covers diffuse
sources, atoms and mixtures without a pixel approximation.

## ii. Key results

- `Optics.SourceCoherence.variance` gives the exact coherence deficit.
- `Optics.SourceCoherence.leakage` bounds diffuse flux outside a noisy phase region.
- `Optics.SourceCoherence.full_iff` describes all full contrast sources.
- `Optics.SourceCoherence.lattice_support` localizes a planar distribution at full contrast.

## iii. Table of contents

- A. Normalized visibility
- B. Equality and phase support
- C. Planar source localization

## iv. References

- See the phasor convention in `Physlib.Optics.FringeContrast`.

-/

@[expose] public section

noncomputable section

namespace Optics.SourceCoherence

open MeasureTheory FringeContrast
open scoped ComplexConjugate

/-!

## A. Normalized visibility

-/

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- Complex visibility per unit flux. -/
def coherence (θ : X → ℝ) : ℂ := ∫ x, phasor (θ x) ∂μ

private lemma unit (t : ℝ) : ‖phasor t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

omit [MeasurableSpace X] in
private lemma deviation (θ : X → ℝ) (z : ℂ) :
    (fun x => ‖phasor (θ x) - z‖ ^ 2) =
      fun x => (1 + ‖z‖ ^ 2) - 2 * RCLike.re (phasor (θ x) * conj z) := by
  funext x
  have h := congrArg (fun t : ℝ => t ^ 2) (unit (θ x))
  change ‖phasor (θ x)‖ ^ 2 = 1 ^ 2 at h
  change _ = _ - 2 * (phasor (θ x) * conj z).re
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im] at h ⊢
  linarith

private lemma integrable_phase {θ : X → ℝ} (h : Measurable θ) :
    Integrable (fun x => phasor (θ x)) μ := by
  have hc : Continuous phasor := by unfold phasor; fun_prop
  exact Integrable.of_bound (hc.measurable.comp h).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => (unit (θ x)).le)

/-- Mean squared deviation from the complex centroid, with no phase unwrapping. -/
lemma variance {θ : X → ℝ} (h : Measurable θ) :
    (∫ x, ‖phasor (θ x) - coherence μ θ‖ ^ 2 ∂μ) = 1 - ‖coherence μ θ‖ ^ 2 := by
  let z := coherence μ θ
  have hi := (integrable_phase μ h).mul_const (conj z)
  change (∫ x, ‖phasor (θ x) - z‖ ^ 2 ∂μ) = 1 - ‖z‖ ^ 2
  rw [deviation θ z, integral_sub (integrable_const _) (hi.re.const_mul 2),
    integral_const_mul, integral_re hi, integral_mul_const]
  change (∫ _ : X, (1 + ‖z‖ ^ 2) ∂μ) - 2 * (z * conj z).re = _
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  simp only [integral_const, probReal_univ, one_smul]
  ring

/-- Mean squared discrepancy from a measured complex visibility. The squared
measurement error adds exactly to the intrinsic contrast deficit. -/
lemma measured_variance {θ : X → ℝ} (h : Measurable θ) (y : ℂ) :
    (∫ x, ‖phasor (θ x) - y‖ ^ 2 ∂μ) =
      1 - ‖coherence μ θ‖ ^ 2 + ‖coherence μ θ - y‖ ^ 2 := by
  have hi := (integrable_phase μ h).mul_const (conj y)
  rw [deviation θ y, integral_sub (integrable_const _) (hi.re.const_mul 2),
    integral_const_mul, integral_re hi, integral_mul_const]
  change (∫ _ : X, (1 + ‖y‖ ^ 2) ∂μ) - 2 * (coherence μ θ * conj y).re = _
  simp only [integral_const, probReal_univ, one_smul, Complex.sq_norm,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

/-- Upper bound on the brightness outside a joint phase tolerance region from
finite noisy visibility data. The threshold is in summed squared chord units. -/
lemma leakage {K : Type*} (B : Finset K) (θ : K → X → ℝ) (h : ∀ k, Measurable (θ k))
    (y : K → ℂ) (ε : K → ℝ) (he : ∀ k ∈ B, ‖coherence μ (θ k) - y k‖ ≤ ε k)
    (d : ℝ) :
    d * μ.real {x | d ≤ ∑ k ∈ B, ‖phasor (θ k x) - y k‖ ^ 2} ≤
      ∑ k ∈ B, (1 - ‖coherence μ (θ k)‖ ^ 2 + ε k ^ 2) := by
  have hi (k : K) (_ : k ∈ B) : Integrable (fun x => ‖phasor (θ k x) - y k‖ ^ 2) μ := by
    rw [deviation]
    exact (integrable_const _).sub
      (((integrable_phase μ (h k)).mul_const (conj (y k))).re.const_mul 2)
  have hn : 0 ≤ᵐ[μ] fun x => ∑ k ∈ B, ‖phasor (θ k x) - y k‖ ^ 2 :=
    Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (mul_meas_ge_le_integral_of_nonneg hn (integrable_finsetSum _ hi) d).trans
  rw [integral_finsetSum _ hi]
  apply Finset.sum_le_sum
  intro k hk
  rw [measured_variance μ (h k)]
  exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) (he k hk) _)

/-!

## B. Equality and phase support

-/

/-- The whole emitting measure lies on one phase class exactly at full contrast. -/
lemma full_iff {θ : X → ℝ} (h : Measurable θ) :
    ‖coherence μ θ‖ = 1 ↔ ∃ t : ℝ, ∀ᵐ x ∂μ, ∃ n : ℤ, θ x - t = n * (2 * Real.pi) := by
  constructor
  · intro he
    let z := coherence μ θ
    have hi : Integrable (fun x => ‖phasor (θ x) - z‖ ^ 2) μ := by
      rw [deviation]
      exact (integrable_const _).sub (((integrable_phase μ h).mul_const (conj z)).re.const_mul 2)
    have hz : (∫ x, ‖phasor (θ x) - z‖ ^ 2 ∂μ) = 0 := by
      rw [variance μ h, he]
      norm_num
    have ha := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp hz
    have hb : ∀ᵐ x ∂μ, phasor (θ x) = z := by
      filter_upwards [ha] with x hx
      simpa [sub_eq_zero] using hx
    obtain ⟨y, hy⟩ := hb.exists
    refine ⟨θ y, ?_⟩
    filter_upwards [hb] with x hx
    exact (phasor_eq_iff _ _).mp (hx.trans hy.symm)
  · rintro ⟨t, ht⟩
    have he : (fun x => phasor (θ x)) =ᵐ[μ] fun _ => phasor t :=
      ht.mono fun _ hx => (phasor_eq_iff _ _).mpr hx
    rw [coherence, integral_congr_ae he, integral_const, probReal_univ, one_smul, unit]

/-!

## C. Planar source localization

-/

open SpatialAliasing

/-- Two positions agree in phase exactly at an integral cycle offset. -/
lemma phase_class (u x y : Point) :
    phasor (phase u x) = phasor (phase u y) ↔ ∃ m : ℤ, cycles u (x - y) = m := by
  have he : phase u (x - y) = phase u x - phase u y := by
    simp only [phase, cycles, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [← one_iff, he, ← show phasor 0 = 1 by simp [phasor],
    phasor_eq_iff, phasor_eq_iff, sub_zero]

private lemma measurable_phase (u : Point) : Measurable (phase u) := by
  have hc : Continuous (phase u) := by unfold phase cycles; fun_prop
  exact hc.measurable

/-- At full contrast on two independent baselines, even an extended brightness
distribution is concentrated on a single translate of the reciprocal lattice.
Conversely every probability measure concentrated there achieves full contrast. -/
lemma lattice_support (ν : Measure Point) [IsProbabilityMeasure ν] (u v : Point)
    (h : area u v ≠ 0) :
    (‖coherence ν (phase u)‖ = 1 ∧ ‖coherence ν (phase v)‖ = 1) ↔
      ∃ y : Point, ∀ᵐ x ∂ν, ∃ m n : ℤ, x - y = reciprocal u v m n := by
  rw [full_iff ν (measurable_phase u), full_iff ν (measurable_phase v)]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    obtain ⟨y, hya, hyb⟩ := (ha.and hb).exists
    refine ⟨y, ?_⟩
    filter_upwards [ha, hb] with x hxa hxb
    apply (lattice_iff u v (x - y) h).mp
    rw [← phase_class, ← phase_class]
    exact ⟨((phasor_eq_iff _ _).mpr hxa).trans ((phasor_eq_iff _ _).mpr hya).symm,
      ((phasor_eq_iff _ _).mpr hxb).trans ((phasor_eq_iff _ _).mpr hyb).symm⟩
  · rintro ⟨y, hy⟩
    have he : ∀ᵐ x ∂ν, phasor (phase u x) = phasor (phase u y) ∧
        phasor (phase v x) = phasor (phase v y) := by
      filter_upwards [hy] with x hx
      rw [phase_class, phase_class]
      exact (lattice_iff u v (x - y) h).mpr hx
    exact ⟨⟨phase u y, he.mono fun _ hx => (phasor_eq_iff _ _).mp hx.1⟩,
      ⟨phase v y, he.mono fun _ hx => (phasor_eq_iff _ _).mp hx.2⟩⟩

end Optics.SourceCoherence

end
