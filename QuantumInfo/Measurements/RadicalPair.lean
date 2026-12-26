/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import QuantumInfo.Measurements.SensorEvidence

/-!
# Triplet yield of a two-state radical pair

The reaction flux determines the asymptotic yield for any solution of the mixing equations.

## i. Overview

The model starts in a singlet and retains only the singlet and zero-projection
triplet. A constant signed angular frequency difference drives coherent mixing.
Both states react at a common rate, giving exponential survival. The functions
extend to the real line for differentiation. Elapsed times are nonnegative.
The model omits hyperfine structure, other triplet states, and relaxation.
It describes a possible sensor element and makes no organism-level prediction.

## ii. Key results

- `GuessTrial.RadicalPair.unique` proves uniqueness by a conserved squared distance.
- `GuessTrial.RadicalPair.product_flux` verifies an explicit solution for the product.
- `GuessTrial.RadicalPair.yield_limit` derives the yield from the flux law.

## iii. Table of contents

- A. Coherent evolution
- B. Recombination

## iv. References

For background on coherent spin conversion see "Spin-chemistry concepts for
spintronics scientists" (2017), https://pmc.ncbi.nlm.nih.gov/articles/PMC5530719/.
The two-state equations and survival law here are model assumptions.
-/

@[expose] public section
noncomputable section

namespace GuessTrial

/-- Singlet-born pair with equal, strictly positive recombination rates. -/
structure RadicalPair where
  rate : ℝ
  positive : 0 < rate

namespace RadicalPair

open Filter Real

/-! ## A. Coherent evolution -/

/-- Real singlet amplitude and imaginary triplet quadrature, conditional on
survival. The triplet amplitude is `-i b` and the off-diagonal frequency is `ω/2`. -/
structure Mixing (ω : ℝ) (a b : ℝ → ℝ) : Prop where
  singlet : a 0 = 1
  triplet : b 0 = 0
  da : ∀ t, HasDerivAt a (-(ω / 2) * b t) t
  db : ∀ t, HasDerivAt b (ω / 2 * a t) t

lemma rotation (ω : ℝ) :
    Mixing ω (fun t ↦ cos (ω / 2 * t)) (fun t ↦ sin (ω / 2 * t)) where
  singlet := by simp
  triplet := by simp
  da t := by
    apply ((hasDerivAt_id' t).const_mul (ω / 2)).cos.congr_deriv
    ring
  db t := by
    apply ((hasDerivAt_id' t).const_mul (ω / 2)).sin.congr_deriv
    ring

/-- Any two solutions with the same initial state have constant squared
distance zero. This fixes both quadratures, including their signs. -/
lemma unique {ω : ℝ} {a b c d : ℝ → ℝ} (h : Mixing ω a b) (j : Mixing ω c d)
    (t : ℝ) : a t = c t ∧ b t = d t := by
  let f := fun x ↦ (a x - c x) * (a x - c x) + (b x - d x) * (b x - d x)
  have hf (x) : HasDerivAt f 0 x := by
    have u := (h.da x).sub (j.da x)
    have v := (h.db x).sub (j.db x)
    apply ((u.mul u).add (v.mul v)).congr_deriv
    simp only [Pi.sub_apply]
    ring
  have he := is_const_of_deriv_eq_zero (fun x ↦ (hf x).differentiableAt)
    (fun x ↦ (hf x).deriv) t 0
  simp only [f, h.singlet, h.triplet, j.singlet, j.triplet, sub_self, mul_zero, add_zero] at he
  have hz := (add_eq_zero_iff_of_nonneg (mul_self_nonneg _) (mul_self_nonneg _)).mp he
  exact ⟨sub_eq_zero.mp (mul_self_eq_zero.mp hz.1), sub_eq_zero.mp (mul_self_eq_zero.mp hz.2)⟩

/-- The conditional triplet probability oscillates at the splitting frequency. -/
lemma triplet_sq {ω : ℝ} {a b : ℝ → ℝ} (h : Mixing ω a b) (t : ℝ) :
    b t ^ 2 = (1 - cos (ω * t)) / 2 := by
  rw [(unique h (rotation ω) t).2, show ω * t = 2 * (ω / 2 * t) by ring,
    cos_two_mul_eq_one_sub]
  ring

/-! ## B. Recombination -/

variable (q : RadicalPair)

/-- The integrated triplet product predicted by coherent mixing and exponential survival. -/
def product (ω t : ℝ) : ℝ :=
  (ω ^ 2 - exp (-(q.rate * t)) * (q.rate ^ 2 + ω ^ 2 -
    q.rate ^ 2 * cos (ω * t) + q.rate * ω * sin (ω * t))) / (2 * (q.rate ^ 2 + ω ^ 2))

lemma denom_pos (ω : ℝ) : 0 < 2 * (q.rate ^ 2 + ω ^ 2) :=
  mul_pos (by norm_num) (add_pos_of_pos_of_nonneg (pow_pos q.positive _) (sq_nonneg _))

lemma product_zero (ω : ℝ) : q.product ω 0 = 0 := by
  simp [product]

/-- The accumulated product has the required reaction flux at every time. -/
lemma product_flux {ω : ℝ} {a b : ℝ → ℝ} (h : Mixing ω a b) (t : ℝ) :
    HasDerivAt (q.product ω) (q.rate * exp (-(q.rate * t)) * b t ^ 2) t := by
  have hu := (hasDerivAt_id' t).const_mul ω
  have hv := ((hasDerivAt_id' t).const_mul q.rate).neg.exp
  have hw := ((hu.cos.const_mul (q.rate ^ 2)).const_sub
    (q.rate ^ 2 + ω ^ 2)).add (hu.sin.const_mul (q.rate * ω))
  apply (((hv.mul hw).const_sub (ω ^ 2)).div_const (2 * (q.rate ^ 2 + ω ^ 2))).congr_deriv
  simp only [Pi.add_apply, Pi.neg_apply]
  rw [triplet_sq h, div_eq_iff (q.denom_pos ω).ne']
  ring

/-- The asymptotic triplet yield as a probability. -/
def fraction (ω : ℝ) : Prob :=
  ⟨ω ^ 2 / (2 * (q.rate ^ 2 + ω ^ 2)), div_nonneg (sq_nonneg _) (q.denom_pos ω).le,
    (div_le_one (q.denom_pos ω)).mpr (by nlinarith [sq_nonneg q.rate])⟩

/-- Exponential survival kills any bounded oscillatory term. -/
lemma decay (f : ℝ → ℝ) (hf : ∀ t, |f t| ≤ 1) :
    Tendsto (fun t ↦ exp (-(q.rate * t)) * f t) atTop (nhds 0) := by
  have h : Tendsto (fun t ↦ exp (-(q.rate * t))) atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop q.positive)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun _ ↦ norm_nonneg _) _ h
  intro t
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_right (exp_pos _).le (hf t)

lemma product_limit (ω : ℝ) :
    Tendsto (q.product ω) atTop (nhds (q.fraction ω : ℝ)) := by
  have he : Tendsto (fun t ↦ exp (-(q.rate * t))) atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop q.positive)
  have hc := q.decay (fun t ↦ cos (ω * t)) (fun _ ↦ abs_cos_le_one _)
  have hs := q.decay (fun t ↦ sin (ω * t)) (fun _ ↦ abs_sin_le_one _)
  have hu := ((he.mul_const (q.rate ^ 2 + ω ^ 2)).sub (hc.const_mul (q.rate ^ 2))).add
    (hs.const_mul (q.rate * ω))
  have hv := ((tendsto_const_nhds (x := ω ^ 2)).sub hu).div_const (2 * (q.rate ^ 2 + ω ^ 2))
  simp only [zero_mul, mul_zero, sub_zero, add_zero] at hv
  apply hv.congr
  intro t
  unfold product
  ring

/-- Every solution starting with no product and integrating the triplet flux
has the same infinite-time yield. No terminal value is assumed. -/
lemma yield_limit {ω : ℝ} {a b p : ℝ → ℝ} (h : Mixing ω a b) (hp : p 0 = 0)
    (hflux : ∀ t, HasDerivAt p (q.rate * exp (-(q.rate * t)) * b t ^ 2) t) :
    Tendsto p atTop (nhds (q.fraction ω : ℝ)) := by
  have hf (x) : HasDerivAt (p - q.product ω) 0 x :=
    ((hflux x).sub (q.product_flux h x)).congr_deriv (sub_self _)
  have he : p = q.product ω := by
    funext t
    have hu := is_const_of_deriv_eq_zero (fun x ↦ (hf x).differentiableAt)
      (fun x ↦ (hf x).deriv) t 0
    rw [Pi.sub_apply, Pi.sub_apply, hp, q.product_zero, sub_zero] at hu
    exact sub_eq_zero.mp hu
  rw [he]
  exact q.product_limit ω

end RadicalPair

end GuessTrial

end
