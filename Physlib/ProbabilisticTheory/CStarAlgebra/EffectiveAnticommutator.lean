/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.ProbabilisticTheory.CStarAlgebra.AnticommutingBias

/-!
# Effective anticommutator bias bounds

## i. Overview

An observable family's effective anticommutator matrix consists of real
parts of the state's second moments. Its covariance is the difference
between this matrix and the outer product of the mean vector. A spectral
upper certificate or a row sum certificate bounds the squared means,
even without exact anticommutation.

## ii. Key results

- `effectiveGram_eq_anticommutator`: the symmetric effective anticommutator.
- `weighted_bias_sq_le_effectiveGram`: exact quadratic bias certificate.
- `sum_sq_le_of_effectiveGram_cap`: spectral cap.
- `sum_sq_le_of_effectiveGram_rowSum`: computable row-sum cap.

## iii. Table of contents

- A. Effective anticommutators
- B. Spectral and row-sum certificates
- C. Sharpness and boundary controls

## iv. References

- J. Kaniewski, M. Tomamichel and S. Wehner, *Entropic uncertainty from
  effective anti-commutators*, arXiv:1402.5722.
-/

@[expose] public section

open Matrix Finset

namespace ProbabilisticTheory.State

variable {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]

/-! ## A. Effective anticommutators -/

/-- The real second moment matrix of an observable family in a state. -/
noncomputable def effectiveGram (ω : (ofCStarAlgebra 𝒜).State) {ι : Type*}
    (a : ι → selfAdjoint 𝒜) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (ω.extend ((a i : 𝒜) * a j)).re

/-- The effective Gram entries are symmetric, even when the observables do not commute. -/
lemma effectiveGram_comm (ω : (ofCStarAlgebra 𝒜).State) {ι : Type*}
    (a : ι → selfAdjoint 𝒜) (i j : ι) :
    ω.effectiveGram a i j = ω.effectiveGram a j i := by
  have h := congrArg Complex.re (extend_mul_swap ω (a i) (a j))
  simpa only [effectiveGram, Matrix.of_apply, Complex.star_def, Complex.conj_re] using h.symm

/-- The Gram entries are the state's effective anticommutators divided by two. -/
lemma effectiveGram_eq_anticommutator (ω : (ofCStarAlgebra 𝒜).State) {ι : Type*}
    (a : ι → selfAdjoint 𝒜) (i j : ι) :
    ω.effectiveGram a i j =
      (ω.extend ((a i : 𝒜) * a j + (a j : 𝒜) * a i)).re / 2 := by
  have h := ω.effectiveGram_comm a i j
  simp only [effectiveGram, Matrix.of_apply] at h ⊢
  rw [map_add, Complex.add_re, ← h]
  ring

/-- The covariance matrix is exactly the effective Gram matrix minus the
outer product of the bias vector. -/
lemma covarianceMatrix_eq_effectiveGram_sub (ω : (ofCStarAlgebra 𝒜).State) {ι : Type*}
    (a : ι → selfAdjoint 𝒜) :
    ω.covarianceMatrix a = ω.effectiveGram a -
      Matrix.of (fun i j => ω (a i) * ω (a j)) := by
  ext i j
  simp [covarianceMatrix, effectiveGram, covariance_eq_re_sub_mul]

/-- In every real direction, the squared weighted mean is at most the raw second moment. -/
lemma weighted_bias_sq_le_effectiveGram (ω : (ofCStarAlgebra 𝒜).State)
    {ι : Type*} [Fintype ι] (a : ι → selfAdjoint 𝒜) (x : ι → ℝ) :
    (x ⬝ᵥ (fun i => ω (a i))) ^ 2 ≤ x ⬝ᵥ (ω.effectiveGram a *ᵥ x) := by
  let v : ι → ℝ := fun i => ω (a i)
  have hrow (i : ι) :
      (Matrix.of (fun i j => v i * v j) *ᵥ x) i = v i * (v ⬝ᵥ x) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have houter : x ⬝ᵥ (Matrix.of (fun i j => v i * v j) *ᵥ x) = (x ⬝ᵥ v) ^ 2 := by
    simp only [dotProduct, hrow, ← mul_assoc, ← Finset.sum_mul]
    rw [show (∑ j, v j * x j) = ∑ j, x j * v j from Finset.sum_congr rfl fun j _ => mul_comm _ _]
    ring
  have hp := (ω.posSemidef_covarianceMatrix a).dotProduct_mulVec_nonneg x
  rw [star_trivial, covarianceMatrix_eq_effectiveGram_sub, Matrix.sub_mulVec,
    dotProduct_sub] at hp
  change 0 ≤ x ⬝ᵥ (ω.effectiveGram a *ᵥ x) -
    x ⬝ᵥ (Matrix.of (fun i j => v i * v j) *ᵥ x) at hp
  rw [houter] at hp
  exact sub_nonneg.mp hp

/-! ## B. Spectral and row-sum certificates -/

/-- A quadratic upper certificate for the effective Gram controls the entire bias vector. -/
lemma sum_sq_le_of_effectiveGram_quadratic (ω : (ofCStarAlgebra 𝒜).State)
    {ι : Type*} [Fintype ι] (a : ι → selfAdjoint 𝒜) (c : ℝ) (hc : 0 ≤ c)
    (hcap : ∀ x : ι → ℝ, x ⬝ᵥ (ω.effectiveGram a *ᵥ x) ≤ c * ∑ i, x i ^ 2) :
    ∑ i, (ω (a i)) ^ 2 ≤ c := by
  let v : ι → ℝ := fun i => ω (a i)
  let S : ℝ := ∑ i, v i ^ 2
  have hdot : v ⬝ᵥ v = S := by simp [dotProduct, S, pow_two]
  have h := (ω.weighted_bias_sq_le_effectiveGram a v).trans (hcap v)
  change (v ⬝ᵥ v)^2 ≤ c*S at h
  rw [hdot] at h
  change S ≤ c
  by_contra! hn
  have hp : 0 < S * (S-c) := mul_pos (hc.trans_lt hn) (sub_pos.mpr hn)
  nlinarith

/-- Matrix-order version: a positive semidefinite spectral cap is sufficient. -/
lemma sum_sq_le_of_effectiveGram_cap (ω : (ofCStarAlgebra 𝒜).State)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → selfAdjoint 𝒜) (c : ℝ)
    (hc : 0 ≤ c) (hcap : (c • (1 : Matrix ι ι ℝ) - ω.effectiveGram a).PosSemidef) :
    ∑ i, (ω (a i)) ^ 2 ≤ c := by
  apply ω.sum_sq_le_of_effectiveGram_quadratic a c hc
  intro x
  have h := hcap.dotProduct_mulVec_nonneg x
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul] at h
  simpa only [smul_eq_mul, dotProduct, ← pow_two] using sub_nonneg.mp h

private lemma mul_mul_le_abs_sq (x y z : ℝ) :
    x * z * y ≤ |z| * (x^2 + y^2) / 2 := by
  calc
    _ ≤ |x*z*y| := le_abs_self _
    _ = |z| * (|x| * |y|) := by rw [abs_mul, abs_mul]; ring
    _ ≤ _ := by
      have h : |x| * |y| ≤ (x^2+y^2)/2 := by
        nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h (abs_nonneg z)

/-- A symmetric real matrix is quadratically bounded by its maximum absolute row sum. -/
private lemma quadratic_le_rowSum {ι : Type*} [Fintype ι] (G : Matrix ι ι ℝ)
    (hsym : ∀ i j, G i j = G j i) (c : ℝ)
    (hcap : ∀ i, ∑ j, |G i j| ≤ c) (x : ι → ℝ) :
    x ⬝ᵥ (G *ᵥ x) ≤ c * ∑ i, x i ^ 2 := by
  classical
  have hpair (i j : ι) :
      x i * (G i j * x j) ≤ (|G i j| * x i^2 + |G j i| * x j^2)/2 := by
    rw [← hsym i j, ← mul_add, ← mul_assoc]
    exact mul_mul_le_abs_sq _ _ _
  have hsum : (∑ i, ∑ j, (|G i j| * x i^2 + |G j i| * x j^2)/2) =
      ∑ i, (∑ j, |G i j|) * x i^2 := by
    have hh : (∑ i, ∑ j, |G j i| * x j^2) = ∑ i, ∑ j, |G i j| * x i^2 :=
      Finset.sum_comm
    calc
      _ = (∑ i, ∑ j, (|G i j| * x i^2 + |G j i| * x j^2))/2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_div]
      _ = ((∑ i, ∑ j, |G i j| * x i^2) + (∑ i, ∑ j, |G j i| * x j^2))/2 := by
        simp only [Finset.sum_add_distrib]
      _ = ∑ i, ∑ j, |G i j| * x i^2 := by rw [hh]; ring
      _ = _ := Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
  calc
    _ = ∑ i, ∑ j, x i * (G i j * x j) := by simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    _ ≤ ∑ i, ∑ j, (|G i j| * x i^2 + |G j i| * x j^2)/2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
    _ = _ := hsum
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hcap i) (sq_nonneg _)

/-- Absolute row sums bound the total bias, without assuming exact anticommutation. -/
lemma sum_sq_le_of_effectiveGram_rowSum (ω : (ofCStarAlgebra 𝒜).State)
    {ι : Type*} [Fintype ι] (a : ι → selfAdjoint 𝒜) (c : ℝ) (hc : 0 ≤ c)
    (hcap : ∀ i, ∑ j, |ω.effectiveGram a i j| ≤ c) :
    ∑ i, (ω (a i)) ^ 2 ≤ c :=
  ω.sum_sq_le_of_effectiveGram_quadratic a c hc
    (quadratic_le_rowSum _ (ω.effectiveGram_comm a) c hcap)

/-! ## C. Sharpness and boundary controls -/

/-- Repeated identity observables have rank-one all-ones effective Gram and
attain the row-sum cap exactly, for every finite index type. -/
lemma effectiveGram_repeated_identity (ω : (ofCStarAlgebra 𝒜).State)
    {ι : Type*} [Fintype ι] :
    (∀ i j : ι, ω.effectiveGram (fun _ : ι => (1 : selfAdjoint 𝒜)) i j = 1) ∧
    (∀ i : ι, ∑ j : ι, |ω.effectiveGram (fun _ : ι => (1 : selfAdjoint 𝒜)) i j| =
      Fintype.card ι) ∧ (∑ _i : ι, (ω (1 : selfAdjoint 𝒜))^2) = Fintype.card ι := by
  simp [effectiveGram]

/-- Retaining only the unit diagonal is insufficient: two repeated identity
observables have diagonal one but squared bias sum two. -/
lemma effectiveGram_diagonal_only_false (ω : (ofCStarAlgebra 𝒜).State) :
    (∀ i : Fin 2, ω.effectiveGram (fun _ : Fin 2 => (1 : selfAdjoint 𝒜)) i i = 1) ∧
      ¬ ((∑ _i : Fin 2, (ω (1 : selfAdjoint 𝒜))^2) ≤ 1) := by
  simp [effectiveGram]

end ProbabilisticTheory.State
