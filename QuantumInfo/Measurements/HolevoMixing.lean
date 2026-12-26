/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.FlaggedHolevo

/-!
# Information retained beyond the recombination flag

The live quantum contribution to the flagged Holevo quantity is nonnegative.

## i. Overview

In any basis the diagonal entries are obtained from the eigenvalues by
a doubly stochastic matrix of squared unitary overlaps. This gives an
entropy inequality for subnormalized positive matrices. We apply it in
the eigenbasis of the pooled live block, then use classical concavity
with the posterior conditional on survival. Zero mass is allowed.

## ii. Key results

- `peierls` compares the spectral entropy and the diagonal entropy.
- `pool_uncertainty` proves concavity for arbitrary nonnegative masses.
- `flag_le_chi` bounds the information lost by forgetting the live block.

## iii. Table of contents

- A. Measurement in a basis
- B. Homogeneous mixing

## iv. References

The flagged state and entropy convention are defined in
`QuantumInfo.Measurements.FlaggedHolevo`.
-/

@[expose] public section
noncomputable section

namespace GuessTrial.OpenSpin.Holevo

open Matrix Real Unitary BinaryChannel.Feedback
open scoped ComplexOrder

/-! ## A. Measurement in a basis -/

variable {D M : Type*} [Fintype D] [DecidableEq D] [Fintype M]

/-- Diagonal population after a unitary change of basis. -/
def population (U : unitaryGroup D ℂ) (X : Op D) (i : D) : ℝ :=
  (conjStarAlgAut ℂ _ U X i i).re

lemma row_sq (U : unitaryGroup D ℂ) (i : D) :
    ∑ j, Complex.normSq (U.val i j) = 1 := by
  have h := congrArg (fun X : Op D ↦ (X i i).re) U.2.2
  simpa only [star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
    Complex.mul_conj, Complex.re_sum, Complex.ofReal_re, one_apply_eq, Complex.one_re] using h

lemma col_sq (U : unitaryGroup D ℂ) (j : D) :
    ∑ i, Complex.normSq (U.val i j) = 1 := by
  simpa only [coe_star, star_eq_conjTranspose, conjTranspose_apply, Complex.star_def,
    Complex.normSq_conj] using row_sq (star U) j

lemma population_spectral (U : unitaryGroup D ℂ) {X : Op D} (hX : PosSemidef X) (i : D) :
    population U X i = ∑ j, Complex.normSq ((U * hX.1.eigenvectorUnitary).val i j) *
      hX.1.eigenvalues j := by
  let V := U * hX.1.eigenvectorUnitary
  unfold population
  conv_lhs => rw [hX.1.spectral_theorem, ← conjStarAlgAut_mul_apply, conjStarAlgAut_apply,
    Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_diagonal, star_eq_conjTranspose, conjTranspose_apply]
  simp only [Complex.star_def]
  rw [mul_right_comm, Complex.mul_conj, Function.comp_apply]
  change ((Complex.normSq (V.val i j) : ℂ) * (hX.1.eigenvalues j : ℂ)).re = _
  rw [Complex.re_ofReal_mul, Complex.ofReal_re]

lemma population_nonneg (U : unitaryGroup D ℂ) {X : Op D} (hX : PosSemidef X) (i : D) :
    0 ≤ population U X i := by
  rw [population_spectral U hX]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (Complex.normSq_nonneg _)
    (hX.eigenvalues_nonneg j)

/-- Mixing the eigenvalues by squared overlaps can only increase entropy. -/
lemma peierls (U : unitaryGroup D ℂ) {X : Op D} (hX : PosSemidef X) :
    entropy X hX ≤ ∑ i, negMulLog (population U X i) := by
  let V := U * hX.1.eigenvectorUnitary
  have h (i : D) : ∑ j, Complex.normSq (V.val i j) * negMulLog (hX.1.eigenvalues j) ≤
      negMulLog (population U X i) := by
    rw [population_spectral U hX]
    exact concaveOn_negMulLog.le_map_sum (w := fun j ↦ Complex.normSq (V.val i j))
      (p := hX.1.eigenvalues) (fun j _ ↦ Complex.normSq_nonneg _) (row_sq V i)
      (fun j _ ↦ hX.eigenvalues_nonneg j)
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h i)
  rw [Finset.sum_comm] at hh
  simpa only [← Finset.sum_mul, col_sq, one_mul, entropy] using hh

lemma population_eigen {X : Op D} (hX : PosSemidef X) (i : D) :
    population (star hX.1.eigenvectorUnitary) X i = hX.1.eigenvalues i := by
  rw [population, hX.1.conjStarAlgAut_star_eigenvectorUnitary, diagonal_apply_eq]
  rfl

lemma population_sum (U : unitaryGroup D ℂ) {X : Op D} (hX : PosSemidef X) :
    ∑ i, population U X i = (trace X).re := by
  simp_rw [population_spectral U hX]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, col_sq, one_mul, eigen_sum hX]

lemma population_pool (U : unitaryGroup D ℂ) (x : M → Memory D) (w : M → ℝ) (j : D) :
    population U (pool x w) j = ∑ i, w i * population U (x i).live j := by
  simp only [population, pool, conjStarAlgAut_apply, Matrix.mul_sum, Matrix.sum_mul,
    mul_smul_comm, smul_mul_assoc, Matrix.sum_apply, Complex.re_sum, Matrix.smul_apply,
    Complex.real_smul, Complex.re_ofReal_mul]

/-! ## B. Homogeneous mixing -/

variable [Nonempty D] [Nonempty M]

omit [DecidableEq D] [Nonempty D] [Nonempty M] in
lemma mix_uncertainty (μ : ProbDistribution M) (p : M → ProbDistribution D) :
    (∑ i, (μ i : ℝ) * ∑ j, negMulLog (p i j)) ≤
      uncertainty (fun j ↦ ∑ i, (μ i : ℝ) * (p i j : ℝ)) := by
  have h : ∑ j, ∑ i, (μ i : ℝ) * (p i j : ℝ) = 1 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ProbDistribution.normalized, mul_one]
  rw [uncertainty, h, negMulLog_one, sub_zero]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun j _ ↦ concaveOn_negMulLog.le_map_sum
    (w := fun i ↦ (μ i : ℝ)) (p := fun i ↦ (p i j : ℝ))
    (fun i _ ↦ (μ i).2.1) μ.normalized (fun i _ ↦ (p i j).2.1)

omit [DecidableEq D] [Nonempty D] [Nonempty M] in
lemma scale_uncertainty (v : D → ℝ) (c : ℝ) :
    uncertainty (fun j ↦ c * v j) = c * uncertainty v := by
  simp only [uncertainty, ← Finset.mul_sum, negMulLog_mul, Finset.sum_add_distrib,
    ← Finset.sum_mul]
  ring

omit [DecidableEq D] in
lemma pool_uncertainty (v : M → D → ℝ) (hv : ∀ i j, 0 ≤ v i j)
    (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * uncertainty (v i)) ≤ uncertainty (fun j ↦ ∑ i, w i * v i j) := by
  choose p hp using fun i ↦ posterior (v i) (hv i)
  let q := fun i ↦ w i * ∑ j, v i j
  obtain ⟨μ, hμ⟩ := posterior q (fun i ↦ mul_nonneg (hw i) (Finset.sum_nonneg fun j _ ↦ hv i j))
  have h1 (i : M) : w i * uncertainty (v i) =
      (∑ k, q k) * ((μ i : ℝ) * ∑ j, negMulLog (p i j)) := by
    rw [← mul_assoc, ← show q i = _ from congrFun hμ i]
    conv_lhs => rw [hp i, uncertainty_scale]
    exact (mul_assoc _ _ _).symm
  have h2 (j : D) : (∑ i, w i * v i j) = (∑ k, q k) * ∑ i, (μ i : ℝ) * (p i j : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, ← show q i = _ from congrFun hμ i, hp i]
    exact (mul_assoc _ _ _).symm
  simp_rw [h1, h2]
  rw [← Finset.mul_sum, scale_uncertainty]
  exact mul_le_mul_of_nonneg_left (mix_uncertainty μ p) (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hw i) (Finset.sum_nonneg fun j _ ↦ hv i j))

/-- Measuring each component in the eigenbasis of the pool proves that
the retained spin contributes nonnegative information beyond the flag. -/
lemma flag_le_chi (x : M → Memory D) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) :
    flag x w ≤ chi x w := by
  let h := pool_positive x w hw
  let U := star h.1.eigenvectorUnitary
  let v := fun i ↦ population U (x i).live
  have hm := pool_uncertainty v (fun i ↦ population_nonneg U (x i).positive) w hw
  have he : (fun j ↦ ∑ i, w i * v i j) = h.1.eigenvalues := by
    funext j
    exact (population_pool U x w j).symm.trans (population_eigen h j)
  rw [he, uncertainty, eigen_sum h, pool_trace] at hm
  rw [split_chi x w hw, le_sub_iff_add_le, add_le_add_iff_left]
  apply le_trans _ hm
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  unfold v uncertainty
  rw [population_sum U (x i).positive]
  exact sub_le_sub (peierls U (x i).positive) le_rfl

lemma chi_nonneg (x : M → Memory D) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ chi x w :=
  (step_nonneg w hw (fun i ↦ alive (x i))).trans (flag_le_chi x w hw)

end GuessTrial.OpenSpin.Holevo

end
