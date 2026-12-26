/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.QuantumMechanics.HilbertSpaces.VectorState
public import Physlib.QuantumMechanics.HilbertSpaces.Qubit.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!

# Binary projective retrodiction

## i. Overview

For separate binary Lüders measurements, the joint weight of the affirmative intermediate
outcome and a rank-one final outcome is the squared modulus of their transition amplitude.
A conditional retrodiction is defined only if the total retained weight is positive.

If the initial field lies in one intermediate subspace and the final field lies in another,
each separate measurement has a certain affirmative retrodiction, provided the fields
are nonorthogonal. This is not a joint measurement and says nothing about circumventing
predictive uncertainty. Summing joint weights over a complete orthonormal final basis
recovers the ordinary Born weight, independently of the postselected ensemble.

## ii. Key results

- `QuantumMechanics.projectiveJointWeight_sum`: ordinary Born marginal.
- `QuantumMechanics.binaryRetrodiction_pre_mem`: certainty from preparation.
- `QuantumMechanics.binaryRetrodiction_post_mem`: certainty from final selection.
- `QuantumMechanics.binaryRetrodiction_two_queries`: separate certainty with common retention.
- `QuantumMechanics.binaryRetrodiction_pre_mem_orthogonal`: zero-weight boundary.

## iii. Table of contents

- A. Projective joint weights and their unconditioned marginal
- B. Conditional certainty and normalization boundary
- C. Qubit control

## iv. References

* Y. Aharonov, P. G. Bergmann and J. L. Lebowitz, Time Symmetry in the Quantum Process
  of Measurement, Phys. Rev. 134 (1964), B1410. DOI: 10.1103/PhysRev.134.B1410.
* P. Li et al., Quantum trajectory of a spin oscillator, continuous retrodiction beyond
  the Heisenberg uncertainty relation, arXiv:2611.08104 (motivation only).

-/

@[expose] public section

open ProbabilisticTheory ContinuousLinearMap Projectivization
open scoped InnerProductSpace LinearAlgebra.Projectivization BigOperators

namespace QuantumMechanics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-!

## A. Projective joint weights and their unconditioned marginal

-/

/-- Unnormalized weight for an affirmative intermediate projection and final rank-one selection. -/
noncomputable def projectiveJointWeight (a b : H) (K : Submodule ℂ H)
    [K.HasOrthogonalProjection] : ℝ :=
  ‖⟪b, K.starProjection a⟫_ℂ‖ ^ 2

lemma projectiveJointWeight_nonneg (a b : H) (K : Submodule ℂ H)
    [K.HasOrthogonalProjection] : 0 ≤ projectiveJointWeight a b K := by
  exact sq_nonneg _

/-- Born norm of the two actual orthogonal projections equals the amplitude weight
when the final vector has unit norm. -/
lemma projectiveJointWeight_eq_projection_norm (a b : H) (hb : ‖b‖ = 1)
    (K : Submodule ℂ H) [K.HasOrthogonalProjection] :
    projectiveJointWeight a b K = ‖(ℂ ∙ b).starProjection (K.starProjection a)‖ ^ 2 := by
  rw [Submodule.starProjection_unit_singleton ℂ hb, norm_smul, hb, mul_one]
  rfl

/-- Summing over a complete finite final basis erases the conditioning and recovers the ordinary
Born weight of the intermediate projection. -/
lemma projectiveJointWeight_sum {ι : Type*} [Fintype ι]
    (B : OrthonormalBasis ι ℂ H) (a : H) (K : Submodule ℂ H)
    [K.HasOrthogonalProjection] :
    ∑ i, projectiveJointWeight a (B i) K = ‖K.starProjection a‖ ^ 2 := by
  exact B.sum_sq_norm_inner_right _

/-- The unconditioned Born weight is also the existing pure vector-state expectation. -/
lemma vectorState_projection_eq_bornWeight (a : H) (ha : ‖a‖ = 1)
    (K : Submodule ℂ H) [K.HasOrthogonalProjection] :
    (vectorState (mk ℂ a (by
      intro h
      simp [h] at ha))).extend K.starProjection = (‖K.starProjection a‖ : ℂ) ^ 2 := by
  rw [extend_vectorState_mk, ha]
  simp only [Complex.ofReal_one, one_pow, div_one]
  have hP : K.starProjection (K.starProjection a) = K.starProjection a :=
    K.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem a)
  conv_lhs => rw [← hP]
  rw [← K.inner_starProjection_left_eq_right, inner_self_eq_norm_sq_to_K]
  rfl

/-!

## B. Conditional certainty and normalization boundary

-/

/-- Total retained weight for a binary projective query. -/
noncomputable def binaryRetention (a b : H) (K : Submodule ℂ H)
    [K.HasOrthogonalProjection] : ℝ :=
  projectiveJointWeight a b K + projectiveJointWeight a b Kᗮ

/-- The affirmative conditional probability, absent at zero retained weight.
The complement is part of the same binary query; different queries are not combined. -/
noncomputable def binaryRetrodiction (a b : H) (K : Submodule ℂ H)
    [K.HasOrthogonalProjection] : Option ℝ :=
  if 0 < binaryRetention a b K then
    some (projectiveJointWeight a b K / binaryRetention a b K)
  else none

/-- The exact affirmative and negative weights if the preparation belongs to the queried space. -/
lemma projectiveJointWeight_pre_mem (a b : H) (K : Submodule ℂ H)
    [K.HasOrthogonalProjection] (ha : a ∈ K) :
    projectiveJointWeight a b K = ‖⟪b, a⟫_ℂ‖ ^ 2 ∧
      projectiveJointWeight a b Kᗮ = 0 := by
  have hP := K.starProjection_eq_self_iff.mpr ha
  have hc : Kᗮ.starProjection a = 0 := by
    rw [Submodule.starProjection_orthogonal, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply_eq_self, hP, sub_self]
  simp [projectiveJointWeight, hP, hc]

/-- The same weights follow if the future selected vector belongs to the queried space. -/
lemma projectiveJointWeight_post_mem (a b : H) (K : Submodule ℂ H)
    [K.HasOrthogonalProjection] (hb : b ∈ K) :
    projectiveJointWeight a b K = ‖⟪b, a⟫_ℂ‖ ^ 2 ∧
      projectiveJointWeight a b Kᗮ = 0 := by
  have hP := K.starProjection_eq_self_iff.mpr hb
  have hc : Kᗮ.starProjection b = 0 := by
    rw [Submodule.starProjection_orthogonal, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply_eq_self, hP, sub_self]
  unfold projectiveJointWeight
  rw [← K.inner_starProjection_left_eq_right, ← Kᗮ.inner_starProjection_left_eq_right,
    hP, hc, inner_zero_left, norm_zero, zero_pow (by decide)]
  exact ⟨rfl, rfl⟩

private lemma binaryRetrodiction_of_weights (a b : H) (K : Submodule ℂ H)
    [K.HasOrthogonalProjection]
    (h : projectiveJointWeight a b K = ‖⟪b, a⟫_ℂ‖ ^ 2 ∧
      projectiveJointWeight a b Kᗮ = 0) (hab : ⟪b, a⟫_ℂ ≠ 0) :
    binaryRetrodiction a b K = some 1 ∧
      binaryRetention a b K = ‖⟪b, a⟫_ℂ‖ ^ 2 := by
  have hpos : 0 < ‖⟪b, a⟫_ℂ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hab)
  have hr : binaryRetention a b K = ‖⟪b, a⟫_ℂ‖ ^ 2 := by
    simp [binaryRetention, h.1, h.2]
  refine ⟨?_, hr⟩
  simp [binaryRetrodiction, hr, h.1, hpos, hpos.ne']

/-- Certain conditional retrodiction from preparation and nonzero transition amplitude. -/
lemma binaryRetrodiction_pre_mem (a b : H) (K : Submodule ℂ H)
    [K.HasOrthogonalProjection] (ha : a ∈ K) (hab : ⟪b, a⟫_ℂ ≠ 0) :
    binaryRetrodiction a b K = some 1 ∧
      binaryRetention a b K = ‖⟪b, a⟫_ℂ‖ ^ 2 :=
  binaryRetrodiction_of_weights a b K (projectiveJointWeight_pre_mem a b K ha) hab

/-- Certain conditional retrodiction from final selection and nonzero transition amplitude. -/
lemma binaryRetrodiction_post_mem (a b : H) (K : Submodule ℂ H)
    [K.HasOrthogonalProjection] (hb : b ∈ K) (hab : ⟪b, a⟫_ℂ ≠ 0) :
    binaryRetrodiction a b K = some 1 ∧
      binaryRetention a b K = ‖⟪b, a⟫_ℂ‖ ^ 2 :=
  binaryRetrodiction_of_weights a b K (projectiveJointWeight_post_mem a b K hb) hab

/-- Two separately queried intermediate projections are certain under preparation and future
selection respectively, on ensembles with the same positive retained weight. -/
lemma binaryRetrodiction_two_queries (a b : H) (K L : Submodule ℂ H)
    [K.HasOrthogonalProjection] [L.HasOrthogonalProjection]
    (ha : a ∈ K) (hb : b ∈ L) (hab : ⟪b, a⟫_ℂ ≠ 0) :
    binaryRetrodiction a b K = some 1 ∧ binaryRetrodiction a b L = some 1 ∧
      binaryRetention a b K = ‖⟪b, a⟫_ℂ‖ ^ 2 ∧
      binaryRetention a b L = ‖⟪b, a⟫_ℂ‖ ^ 2 := by
  obtain ⟨hK, rK⟩ := binaryRetrodiction_pre_mem a b K ha hab
  obtain ⟨hL, rL⟩ := binaryRetrodiction_post_mem a b L hb hab
  exact ⟨hK, hL, rK, rL⟩

/-- Dropping nonorthogonality can destroy the conditional law: no retained events remain. -/
lemma binaryRetrodiction_pre_mem_orthogonal (a b : H) (K : Submodule ℂ H)
    [K.HasOrthogonalProjection] (ha : a ∈ K) (hab : ⟪b, a⟫_ℂ = 0) :
    binaryRetrodiction a b K = none ∧ binaryRetention a b K = 0 := by
  obtain ⟨h1, h0⟩ := projectiveJointWeight_pre_mem a b K ha
  have hr : binaryRetention a b K = 0 := by
    simp [binaryRetention, h1, h0, hab]
  simp [binaryRetrodiction, hr]

/-!

## C. Qubit control

-/

/-- The normalized positive superposition is the X-positive qubit. -/
noncomputable def Qubit.plusVector : Qubit :=
  ((1 / (Real.sqrt 2 : ℂ)) : ℂ) • (Qubit.basis 0 + Qubit.basis 1)

lemma Qubit.norm_plusVector : ‖Qubit.plusVector‖ = 1 := by
  have h0 : ‖Qubit.basis 0‖ = 1 := Qubit.basis.orthonormal.norm_eq_one 0
  have h1 : ‖Qubit.basis 1‖ = 1 := Qubit.basis.orthonormal.norm_eq_one 1
  have h01 : ⟪Qubit.basis 0, Qubit.basis 1⟫_ℂ = 0 := Qubit.basis.orthonormal.inner_eq_zero (by decide)
  have hsq : ‖Qubit.basis 0 + Qubit.basis 1‖ ^ 2 = 2 := by
    rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h01, h0, h1]
    norm_num
  have hsum : ‖Qubit.basis 0 + Qubit.basis 1‖ = Real.sqrt 2 := by
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  rw [Qubit.plusVector, norm_smul, norm_div, norm_one, Complex.norm_real,
    Real.norm_of_nonneg hs.le, hsum]
  field_simp

/-- The overlap probability between Z-positive preparation and X-positive selection is one half. -/
lemma Qubit.plus_overlap_sq : ‖⟪Qubit.plusVector, Qubit.basis 0⟫_ℂ‖ ^ 2 = 1 / 2 := by
  have h0 : ⟪Qubit.basis 0, Qubit.basis 0⟫_ℂ = 1 := Qubit.basis.inner_eq_ite 0 0 |>.trans (if_pos rfl)
  have h10 : ⟪Qubit.basis 1, Qubit.basis 0⟫_ℂ = 0 :=
    Qubit.basis.orthonormal.inner_eq_zero (by decide)
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  rw [Qubit.plusVector, inner_smul_left, inner_add_left, h0, h10, add_zero, mul_one]
  rw [Complex.norm_conj, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hs.le,
    div_pow, one_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]

/-- Z and X can each be retrodicted with certainty in different binary queries, both with
exact retention probability one half. No jointly measured outcome is asserted. -/
lemma Qubit.two_query_retrodiction :
    binaryRetrodiction (Qubit.basis 0) Qubit.plusVector (ℂ ∙ Qubit.basis 0) = some 1 ∧
      binaryRetrodiction (Qubit.basis 0) Qubit.plusVector (ℂ ∙ Qubit.plusVector) = some 1 ∧
      binaryRetention (Qubit.basis 0) Qubit.plusVector (ℂ ∙ Qubit.basis 0) = 1 / 2 ∧
      binaryRetention (Qubit.basis 0) Qubit.plusVector (ℂ ∙ Qubit.plusVector) = 1 / 2 := by
  have hab : ⟪Qubit.plusVector, Qubit.basis 0⟫_ℂ ≠ 0 := by
    intro h
    have hs := Qubit.plus_overlap_sq
    rw [h, norm_zero] at hs
    norm_num at hs
  simpa only [Qubit.plus_overlap_sq] using
    binaryRetrodiction_two_queries (Qubit.basis 0) Qubit.plusVector
      (ℂ ∙ Qubit.basis 0) (ℂ ∙ Qubit.plusVector)
      (Submodule.mem_span_singleton_self _) (Submodule.mem_span_singleton_self _) hab

end QuantumMechanics
