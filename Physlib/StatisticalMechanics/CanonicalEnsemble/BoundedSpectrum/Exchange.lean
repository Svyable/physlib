/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.StatisticalMechanics.CanonicalEnsemble.BoundedSpectrum.Basic

/-!
# First and second variation of the Gibbs variance

An exact identity comparing the Gibbs variance of two spectra, and the conditions it gives at a
maximum.

## i. Overview

The Gibbs variances of two spectra `x` and `y` can be compared without error terms. Let `μ` and `V`
be the mean and the variance of `x`, and put `φ t = exp (- t) * ((t - μ) ^ 2 - V)` and
`ψ t = exp (- t) * (t - μ)`. The difference of the two variances is an explicit expression in the
sums of `φ` and `ψ` over `y`. Moving the energies of `x` along a line and differentiating twice
gives the first and second order conditions at a spectrum of maximal variance.

## ii. Key results

- `exchange_identity` compares the variances of two spectra exactly.
- `first_order_two_sided` and `first_order_left` are the first order conditions.
- `second_order` is the second order condition.

## iii. Table of contents

- A. Calculus at a maximum
- B. The comparison functions
- C. The exchange identity
- D. Variation along a line

## iv. References

* None.
-/

@[expose] public section

namespace CanonicalEnsemble.BoundedSpectrum

open Real Finset Filter Topology

variable {ι : Type*} [Fintype ι]

/-!

## A. Calculus at a maximum

-/

/-- The second derivative at a local maximum is nonpositive. -/
lemma nonpos_of_local_max_second {f f₁ : ℝ → ℝ} {f₂ : ℝ} (h0 : ∀ h, HasDerivAt f (f₁ h) h)
    (h1 : HasDerivAt f₁ f₂ 0) (hz : f₁ 0 = 0) (hmax : ∀ᶠ h in 𝓝 0, f h ≤ f 0) : f₂ ≤ 0 := by
  by_contra hc
  have hd : deriv f = f₁ := funext fun h => (h0 h).deriv
  have hmin : IsLocalMin f 0 := isLocalMin_of_deriv_deriv_pos (by rw [hd, h1.deriv]; linarith)
    (by rw [hd, hz]) (h0 0).continuousAt
  have hc0 : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [hmax, hmin] with h a b using le_antisymm a b
  have := hc0.deriv.deriv.eq_of_nhds
  rw [hd, h1.deriv] at this
  simp at this
  linarith

/-- The derivative at a maximum from the left is nonnegative. -/
lemma nonneg_of_left_max {f : ℝ → ℝ} {f₁ : ℝ} (h0 : HasDerivAt f f₁ 0)
    (hmax : ∀ᶠ h in 𝓝[<] 0, f h ≤ f 0) : 0 ≤ f₁ := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1
    (h0.hasDerivWithinAt (s := Set.Iio 0))
  refine ge_of_tendsto ht ?_
  filter_upwards [hmax, self_mem_nhdsWithin] with h a b
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (by linarith) (by simpa using (Set.mem_Iio.1 b).le)

lemma hasDerivAt_sum_line (x v w : ι → ℝ) {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (h : ℝ) : HasDerivAt (fun h => ∑ i, w i * f (x i + h * v i))
      (∑ i, w i * v i * f' (x i + h * v i)) h := by
  apply HasDerivAt.fun_sum
  intro i _
  have h1 : HasDerivAt (fun h : ℝ => x i + h * v i) (v i) h := by
    simpa using ((hasDerivAt_id h).mul_const (v i)).const_add (x i)
  exact (((hf (x i + h * v i)).comp h h1).const_mul (w i)).congr_deriv (by ring)

lemma hasDerivAt_exp_neg_id (t : ℝ) : HasDerivAt (fun t => exp (-t)) (-exp (-t)) t := by
  simpa using (hasDerivAt_neg t).exp

/-!

## B. The comparison functions

-/

/-- The function `exp (- t) * ((t - μ) ^ 2 - V)`. -/
noncomputable def phi (μ V t : ℝ) : ℝ := exp (-t) * ((t - μ) ^ 2 - V)

/-- The derivative of `phi`. -/
noncomputable def phi₁ (μ V t : ℝ) : ℝ := exp (-t) * (1 + V - (t - μ - 1) ^ 2)

/-- The derivative of `phi₁`. -/
noncomputable def phi₂ (μ V t : ℝ) : ℝ := exp (-t) * ((t - μ - 1) ^ 2 - (1 + V) - 2 * (t - μ - 1))

/-- The function `exp (- t) * (t - μ)`. -/
noncomputable def psi (μ t : ℝ) : ℝ := exp (-t) * (t - μ)

/-- The derivative of `psi`. -/
noncomputable def psi₁ (μ t : ℝ) : ℝ := exp (-t) * (1 - (t - μ))

/-- The derivative of `psi₁`. -/
noncomputable def psi₂ (μ t : ℝ) : ℝ := exp (-t) * ((t - μ) - 2)

lemma hasDerivAt_phi (μ V t : ℝ) : HasDerivAt (phi μ V) (phi₁ μ V t) t := by
  have h : HasDerivAt (phi μ V) _ t :=
    (hasDerivAt_exp_neg_id t).mul ((((hasDerivAt_id t).sub_const μ).pow 2).sub_const V)
  exact h.congr_deriv (by simp [phi₁]; ring)

lemma hasDerivAt_phi₁ (μ V t : ℝ) : HasDerivAt (phi₁ μ V) (phi₂ μ V t) t := by
  have h : HasDerivAt (phi₁ μ V) _ t := (hasDerivAt_exp_neg_id t).mul
    ((((hasDerivAt_id t).sub_const μ).sub_const 1).pow 2 |>.const_sub (1 + V))
  exact h.congr_deriv (by simp [phi₂]; ring)

lemma hasDerivAt_psi (μ t : ℝ) : HasDerivAt (psi μ) (psi₁ μ t) t := by
  have h : HasDerivAt (psi μ) _ t :=
    (hasDerivAt_exp_neg_id t).mul ((hasDerivAt_id t).sub_const μ)
  exact h.congr_deriv (by simp [psi₁]; ring)

lemma hasDerivAt_psi₁ (μ t : ℝ) : HasDerivAt (psi₁ μ) (psi₂ μ t) t := by
  have h : HasDerivAt (psi₁ μ) _ t :=
    (hasDerivAt_exp_neg_id t).mul (((hasDerivAt_id t).sub_const μ).const_sub 1)
  exact h.congr_deriv (by simp [psi₂]; ring)

/-!

## C. The exchange identity

-/

/-- **Exchange identity.** The exact difference of the Gibbs variances of two spectra. -/
lemma exchange_identity [Nonempty ι] (x y : ι → ℝ) :
    gibbsZ y * ∑ i, phi (gibbsMean x) (gibbsVariance x) (y i)
      - (∑ i, psi (gibbsMean x) (y i)) ^ 2 =
    gibbsZ y ^ 2 * (gibbsVariance y - gibbsVariance x) := by
  have h1 : ∑ i, phi (gibbsMean x) (gibbsVariance x) (y i) =
      gibbsZ y * (gibbsVariance y + (gibbsMean y - gibbsMean x) ^ 2) -
        gibbsZ y * gibbsVariance x := by
    simp only [phi, mul_sub, sum_sub_distrib, ← sum_mul]
    rw [sum_exp_mul_sq_sub, gibbsZ]
  have h2 : ∑ i, psi (gibbsMean x) (y i) = gibbsZ y * (gibbsMean y - gibbsMean x) := by
    have := sum_exp_mul_sub_gibbsMean y
    simp only [psi, mul_sub, sum_sub_distrib, ← sum_mul] at this ⊢
    rw [show ∑ i, exp (-y i) = gibbsZ y from rfl] at *
    linarith
  rw [h1, h2]; ring

lemma sum_phi_self [Nonempty ι] (x : ι → ℝ) :
    ∑ i, phi (gibbsMean x) (gibbsVariance x) (x i) = 0 := by
  simp only [phi, mul_sub, sum_sub_distrib, ← sum_mul]
  rw [sum_exp_mul_sq_sub_gibbsMean, gibbsZ]; ring

lemma sum_psi_self [Nonempty ι] (x : ι → ℝ) : ∑ i, psi (gibbsMean x) (x i) = 0 :=
  sum_exp_mul_sub_gibbsMean x

/-!

## D. Variation along a line

-/

/-- The exchange identity for the spectrum `x` moved by `h` in the direction `v`. -/
noncomputable def exchange (x v : ι → ℝ) (h : ℝ) : ℝ :=
  (∑ i, 1 * exp (-(x i + h * v i))) *
      ∑ i, 1 * phi (gibbsMean x) (gibbsVariance x) (x i + h * v i)
    - (∑ i, 1 * psi (gibbsMean x) (x i + h * v i)) ^ 2

/-- The derivative of `exchange` in `h`. -/
noncomputable def exchange₁ (x v : ι → ℝ) (h : ℝ) : ℝ :=
  (∑ i, 1 * v i * -exp (-(x i + h * v i))) *
      (∑ i, 1 * phi (gibbsMean x) (gibbsVariance x) (x i + h * v i)) +
    (∑ i, 1 * exp (-(x i + h * v i))) *
      (∑ i, 1 * v i * phi₁ (gibbsMean x) (gibbsVariance x) (x i + h * v i))
    - 2 * (∑ i, 1 * psi (gibbsMean x) (x i + h * v i)) *
      (∑ i, 1 * v i * psi₁ (gibbsMean x) (x i + h * v i))

lemma exchange_eq [Nonempty ι] (x v : ι → ℝ) (h : ℝ) :
    exchange x v h = gibbsZ (fun i => x i + h * v i) ^ 2 *
      (gibbsVariance (fun i => x i + h * v i) - gibbsVariance x) := by
  rw [← exchange_identity]; simp [exchange, gibbsZ]

lemma hasDerivAt_exchange (x v : ι → ℝ) (h : ℝ) :
    HasDerivAt (exchange x v) (exchange₁ x v h) h := by
  have h1 := hasDerivAt_sum_line x v (fun _ => 1) hasDerivAt_exp_neg_id h
  have h2 := hasDerivAt_sum_line x v (fun _ => 1)
    (hasDerivAt_phi (gibbsMean x) (gibbsVariance x)) h
  have h3 := hasDerivAt_sum_line x v (fun _ => 1) (hasDerivAt_psi (gibbsMean x)) h
  have h4 : HasDerivAt (exchange x v) _ h := (h1.mul h2).sub (h3.pow 2)
  exact h4.congr_deriv (by simp [exchange₁])

lemma exchange₁_zero [Nonempty ι] (x v : ι → ℝ) :
    exchange₁ x v 0 =
      gibbsZ x * ∑ i, v i * phi₁ (gibbsMean x) (gibbsVariance x) (x i) := by
  simp [exchange₁, sum_phi_self, sum_psi_self, gibbsZ]

lemma hasDerivAt_exchange₁_zero [Nonempty ι] (x v : ι → ℝ)
    (hv : ∑ i, v i * phi₁ (gibbsMean x) (gibbsVariance x) (x i) = 0) :
    HasDerivAt (exchange₁ x v)
      (gibbsZ x * (∑ i, v i ^ 2 * phi₂ (gibbsMean x) (gibbsVariance x) (x i)) -
        2 * (∑ i, v i * psi₁ (gibbsMean x) (x i)) ^ 2) 0 := by
  have h1 := hasDerivAt_sum_line x v (fun _ => 1) hasDerivAt_exp_neg_id 0
  have h1' := hasDerivAt_sum_line x v (fun i => 1 * v i) (fun t => (hasDerivAt_exp_neg_id t).neg) 0
  have h2 := hasDerivAt_sum_line x v (fun _ => 1)
    (hasDerivAt_phi (gibbsMean x) (gibbsVariance x)) 0
  have h2' := hasDerivAt_sum_line x v (fun i => 1 * v i)
    (hasDerivAt_phi₁ (gibbsMean x) (gibbsVariance x)) 0
  have h3 := hasDerivAt_sum_line x v (fun _ => 1) (hasDerivAt_psi (gibbsMean x)) 0
  have h3' := hasDerivAt_sum_line x v (fun i => 1 * v i) (hasDerivAt_psi₁ (gibbsMean x)) 0
  have h4 : HasDerivAt (exchange₁ x v) _ 0 :=
    ((h1'.mul h2).add (h1.mul h2')).sub ((h3.const_mul 2).mul h3')
  refine h4.congr_deriv ?_
  simp [sum_phi_self, sum_psi_self, hv, gibbsZ, pow_two]
  ring

/-- The first order condition when the spectrum can move both ways along `v`. -/
lemma first_order_two_sided [Nonempty ι] (x v : ι → ℝ)
    (hmax : ∀ᶠ h in 𝓝 (0:ℝ), gibbsVariance (fun i => x i + h * v i) ≤ gibbsVariance x) :
    ∑ i, v i * phi₁ (gibbsMean x) (gibbsVariance x) (x i) = 0 := by
  have hm : IsLocalMax (exchange x v) 0 := by
    filter_upwards [hmax] with h hh
    rw [exchange_eq, exchange_eq]
    simp only [zero_mul, add_zero, sub_self, mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
  have := hm.hasDerivAt_eq_zero (hasDerivAt_exchange x v 0)
  rw [exchange₁_zero] at this
  exact (mul_eq_zero.1 this).resolve_left (gibbsZ_pos x).ne'

/-- The first order condition when the spectrum can only move against `v`. -/
lemma first_order_left [Nonempty ι] (x v : ι → ℝ)
    (hmax : ∀ᶠ h in 𝓝[<] (0:ℝ), gibbsVariance (fun i => x i + h * v i) ≤ gibbsVariance x) :
    0 ≤ ∑ i, v i * phi₁ (gibbsMean x) (gibbsVariance x) (x i) := by
  have hm : ∀ᶠ h in 𝓝[<] (0:ℝ), exchange x v h ≤ exchange x v 0 := by
    filter_upwards [hmax] with h hh
    rw [exchange_eq, exchange_eq]
    simp only [zero_mul, add_zero, sub_self, mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
  have := nonneg_of_left_max (hasDerivAt_exchange x v 0) hm
  rw [exchange₁_zero] at this
  exact nonneg_of_mul_nonneg_right this (gibbsZ_pos x)

/-- The second order condition when the spectrum can move both ways along `v`. -/
lemma second_order [Nonempty ι] (x v : ι → ℝ)
    (hmax : ∀ᶠ h in 𝓝 (0:ℝ), gibbsVariance (fun i => x i + h * v i) ≤ gibbsVariance x) :
    gibbsZ x * (∑ i, v i ^ 2 * phi₂ (gibbsMean x) (gibbsVariance x) (x i)) ≤
      2 * (∑ i, v i * psi₁ (gibbsMean x) (x i)) ^ 2 := by
  have h1 := first_order_two_sided x v hmax
  have hm : ∀ᶠ h in 𝓝 (0:ℝ), exchange x v h ≤ exchange x v 0 := by
    filter_upwards [hmax] with h hh
    rw [exchange_eq, exchange_eq]
    simp only [zero_mul, add_zero, sub_self, mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
  have := nonpos_of_local_max_second (hasDerivAt_exchange x v)
    (hasDerivAt_exchange₁_zero x v h1) (by rw [exchange₁_zero, h1, mul_zero]) hm
  linarith

end CanonicalEnsemble.BoundedSpectrum
