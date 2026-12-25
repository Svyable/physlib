/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.ProbabilisticTheory.CStarAlgebra.Statistics

/-!
# Bias bounds for anticommuting observables

## i. Overview

For pairwise anticommuting self-adjoint observables with square one, the
vector of state expectation values lies in the Euclidean unit ball.
The exact covariance matrix is the identity minus the outer product of
the bias vector, so its known positivity proves the bound.

## ii. Key results

- `covarianceMatrix_anticommuting`: exact covariance matrix.
- `sum_sq_le_one_of_anticommuting`: the state bias ball.

## iii. Table of contents

- A. Covariance decomposition
- B. Bias bound

## iv. References

- S. Wehner and A. Winter, *Higher entropic uncertainty relations for
  anti-commuting observables*, Journal of Mathematical Physics 49 (2008), Lemma 2.
  [ref: wehner2008higher]
-/

@[expose] public section

open scoped ComplexOrder
open Matrix Finset

namespace ProbabilisticTheory.State

variable {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]

/-! ## A. Covariance decomposition -/

/-- Covariance is the real part of the raw second moment minus the product of means. -/
lemma covariance_eq_re_sub_mul (ω : (ofCStarAlgebra 𝒜).State) (a b : selfAdjoint 𝒜) :
    ω.covariance a b = (ω.extend ((a : 𝒜) * b)).re - ω a * ω b := by
  rw [covariance, coe_centered, coe_centered]
  simp [sub_mul, mul_sub, extend_apply]

/-- Anticommutation kills the real part of the mixed second moment. -/
lemma re_extend_mul_eq_zero_of_anticommuting (ω : (ofCStarAlgebra 𝒜).State)
    (a b : selfAdjoint 𝒜) (h : (a : 𝒜) * b + (b : 𝒜) * a = 0) :
    (ω.extend ((a : 𝒜) * b)).re = 0 := by
  have hh := congrArg (fun x : 𝒜 => (ω.extend x).re) h
  simp only [map_add, map_zero, Complex.add_re, Complex.zero_re] at hh
  have hs := congrArg Complex.re (extend_mul_swap ω a b)
  simp only [Complex.star_def, Complex.conj_re] at hs
  rw [hs] at hh
  linarith

/-- For unit-square, pairwise anticommuting observables the covariance is
the identity matrix minus the outer product of state biases. -/
lemma covarianceMatrix_anticommuting (ω : (ofCStarAlgebra 𝒜).State)
    {ι : Type*} [DecidableEq ι] (a : ι → selfAdjoint 𝒜)
    (hsq : ∀ i, (a i : 𝒜) * a i = 1)
    (hanti : ∀ i j, i ≠ j → (a i : 𝒜) * a j + (a j : 𝒜) * a i = 0) :
    ω.covarianceMatrix a = Matrix.of (fun i j =>
      (if i=j then 1 else 0) - ω (a i) * ω (a j)) := by
  ext i j
  simp only [covarianceMatrix, Matrix.of_apply, covariance_eq_re_sub_mul]
  by_cases hij : i=j
  · subst j
    rw [hsq, extend_one, Complex.one_re, ite_eq_left rfl]
  · rw [re_extend_mul_eq_zero_of_anticommuting ω _ _ (hanti i j hij), ite_eq_right hij]

/-! ## B. Bias bound -/

/-- The squared expectation values of a finite family of pairwise anticommuting
self-adjoint unit-square observables have sum at most one. -/
lemma sum_sq_le_one_of_anticommuting (ω : (ofCStarAlgebra 𝒜).State)
    {ι : Type*} [Fintype ι] (a : ι → selfAdjoint 𝒜)
    (hsq : ∀ i, (a i : 𝒜) * a i = 1)
    (hanti : ∀ i j, i ≠ j → (a i : 𝒜) * a j + (a j : 𝒜) * a i = 0) :
    ∑ i, (ω (a i)) ^ 2 ≤ 1 := by
  classical
  let v : ι → ℝ := fun i => ω (a i)
  let S : ℝ := ∑ i, v i ^ 2
  have hC := covarianceMatrix_anticommuting ω a hsq hanti
  have hrow (i : ι) : (ω.covarianceMatrix a *ᵥ v) i = v i - v i * S := by
    rw [hC]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul]
    rw [Finset.sum_sub_distrib]
    have h0 : (∑ j : ι, (if i=j then (1 : ℝ) else 0) * v j) = v i := by
      simp [ite_mul]
    rw [h0]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      change v i * v j * v j = v i * v j ^ 2
      ring
  have hp := (ω.posSemidef_covarianceMatrix a).dotProduct_mulVec_nonneg v
  simp only [star_trivial, dotProduct, hrow] at hp
  have he : (∑ i : ι, v i * (v i - v i * S)) = S - S * S := by
    simp only [mul_sub, ← mul_assoc, ← pow_two]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    change S - S * S = S - S ^ 2
    ring
  rw [he] at hp
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg (v i)
  change S ≤ 1
  by_contra! h
  nlinarith

/-- Repeating the identity twice gives bias sum two; anticommutation cannot be dropped. -/
lemma repeated_identity_bias (ω : (ofCStarAlgebra 𝒜).State) :
    (∑ _i : Fin 2, (ω (1 : selfAdjoint 𝒜)) ^ 2) = 2 := by
  simp

end ProbabilisticTheory.State
