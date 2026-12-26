/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.ClassicalMechanics.Kuramoto.WeightedOverlap
public import Mathlib.Tactic.FinCases

/-!
# Sharpness controls for weighted overlap certificates

Positive weighting can repair unweighted row tests, but is not a necessary condition.

## i. Overview

A rank-one nonnegative projection has unit spectral bound but an
unweighted row endpoint above one; weights two and one recover the
exact bound. A signed rank-two projection also has unit spectral
bound, yet no strictly positive weights satisfy every scaled absolute
row test. The latter control is algebraic and is not a claim about
nonlinear synchronization.

## ii. Key results

- `rankOne_weighted_sharp`: exact weighted endpoint one.
- `rankOne_unweighted_failure`: the ordinary row bound exceeds one.
- `rankOne_unit_eigenvector`: the unit bound is attained.
- `signedProjection_norm_le_one`: a certified nonexpansive signed Gram.
- `signedProjection_no_positive_weights`: weighted tariff insufficiency as a converse.

## iii. Table of contents

- A. Nonnegative sharpness
- B. Signed cancellation control

## iv. References

The scaled Gershgorin certificate is in
`Physlib.ClassicalMechanics.Kuramoto.WeightedOverlap`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace ClassicalMechanics.KuramotoNetwork

/-!
## A. Nonnegative sharpness
-/

/-- Rank-one projection onto the span of the vector with entries two and one. -/
noncomputable def rankOneControl : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ if i = 0 then (if j = 0 then 4/5 else 2/5)
    else (if j = 0 then 2/5 else 1/5)

/-- The weighting exposing exact equality. -/
noncomputable def rankOneWeights (i : Fin 2) : ℝ := if i = 0 then 2 else 1

/-- The control really is a Gram matrix, and its own square is itself. -/
lemma rankOneControl_gram : rankOneControl * rankOneControlᴴ = rankOneControl := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rankOneControl,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ]

/-- Positive scaling attains exactly the unit certificate for both rows. -/
lemma rankOne_weighted_sharp :
    (∀ i, 0 < rankOneWeights i) ∧
      ∀ i, weightedRowTariff rankOneControl rankOneWeights i = 1 := by
  refine ⟨fun i ↦ ?_,fun i ↦ ?_⟩
  · fin_cases i <;> norm_num [rankOneWeights]
  · rw [weightedRowTariff,Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    fin_cases i <;> norm_num [rankOneWeights,rankOneControl,Fin.sum_univ_succ]

/-- The ordinary row certificate fails despite an exact weighted certificate. -/
lemma rankOne_unweighted_failure :
    weightedRowTariff rankOneControl (fun _ ↦ 1) 0 = 6/5 := by
  rw [weightedRowTariff,Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin 2))]
  norm_num [rankOneControl,Fin.sum_univ_succ]

/-- The unit eigenvalue is attained, so the weighted endpoint cannot be lowered. -/
lemma rankOne_unit_eigenvector : rankOneControl *ᵥ rankOneWeights = rankOneWeights := by
  funext i
  fin_cases i <;> norm_num [Matrix.mulVec,dotProduct,rankOneControl,rankOneWeights,
    Fin.sum_univ_succ]

/-!
## B. Signed cancellation control
-/

/-- Projection onto the plane orthogonal to the all-ones vector. -/
noncomputable def signedProjectionControl : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j ↦ if i = j then 2/3 else -(1/3)

/-- This is its own Gram matrix, not an arbitrary symmetric sign pattern. -/
lemma signedProjectionControl_gram :
    signedProjectionControl * signedProjectionControlᴴ = signedProjectionControl := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [signedProjectionControl,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fin.sum_univ_succ]

/-- The signed Gram is nonexpansive even though its absolute row endpoints exceed one. -/
lemma signedProjection_norm_le_one : ‖signedProjectionControl‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self signedProjectionControlᴴ
  rw [Matrix.conjTranspose_conjTranspose,signedProjectionControl_gram,
    Matrix.l2_opNorm_conjTranspose] at h
  by_contra! hn
  have hm := mul_lt_mul_of_pos_left hn (zero_lt_one.trans hn)
  rw [mul_one,← h] at hm
  exact (lt_irrefl _) hm

/-- No positive weighting can certify this signed projection by the absolute row test. -/
lemma signedProjection_no_positive_weights :
    ¬ ∃ v : Fin 3 → ℝ, (∀ i, 0 < v i) ∧
      ∀ i, weightedRowTariff signedProjectionControl v i ≤ 1 := by
  rintro ⟨v,hv,h⟩
  have hs (i : Fin 3) : weightedRowTariff signedProjectionControl v i * v i =
      (2/3 : ℝ) * v i + ∑ j ∈ Finset.univ.erase i, (1/3 : ℝ) * v j := by
    rw [weightedRowTariff,add_mul,Finset.sum_mul]
    simp only [signedProjectionControl,ite_eq_left rfl]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [ite_eq_right (Finset.ne_of_mem_erase hj).symm]
    norm_num
    field_simp [(hv i).ne']
  have hall (i : Fin 3) : (∑ j, v j) ≤ 2 * v i := by
    have hi := mul_le_mul_of_nonneg_right (h i) (hv i).le
    rw [hs i,one_mul,← Finset.mul_sum,Finset.sum_erase_eq_sub (Finset.mem_univ i)] at hi
    linarith
  have h0 := hall 0
  have h1 := hall 1
  have h2 := hall 2
  norm_num [Fin.sum_univ_succ] at h0 h1 h2
  linarith [hv 0,hv 1,hv 2]

end ClassicalMechanics.KuramotoNetwork
