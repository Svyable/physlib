/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.ClassicalMechanics.Kuramoto.JointChord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic.FinCases

/-!
# Overlap controls for joint chord energy

The Gram matrix detects a shared positive edge missed by separate checks.

## i. Overview

Two negative chords overlap on the centre edge of a three-edge path.
Each has individual resistance tariff four fifths. Their joint Gram
matrix has a common direction of eigenvalue six fifths. The same
stiffnesses arise from a phase configuration with positive physical
couplings and natural frequencies chosen for exact locking.

## ii. Key results

- `overlapGram`: exact two-chord Gram matrix.
- `overlapGram_common_direction`: eigenvalue six fifths.
- `overlapMatrix_not_contraction`: separate tests do not suffice.
- `overlapNetwork_negative_energy`: actual locked physical control.

## iii. Table of contents

- A. Exact joint Gram matrix
- B. Actual phase-locking regression

## iv. References

The joint chord certificate is in
`Physlib.ClassicalMechanics.Kuramoto.JointChord`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace ClassicalMechanics.KuramotoNetwork

/-!
## A. Exact joint Gram matrix
-/

/-- Two negative chords use respectively the first and last two path edges. -/
noncomputable def overlapMatrix : Matrix (Fin 2) (Fin 3) ℝ :=
  fun i j ↦ if j.val = i.val ∨ j.val = i.val + 1 then Real.sqrt (2/5) else 0

/-- The shared centre edge creates the off-diagonal Gram entry two fifths. -/
lemma overlapGram :
    overlapMatrix * overlapMatrixᴴ = fun i j ↦ if i = j then 4/5 else 2/5 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, overlapMatrix] <;>
    rw [← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2) 5] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2/5)]

/-- Individual tariffs are below one, but the joint common direction exceeds one. -/
lemma overlapGram_common_direction :
    (∀ i, (overlapMatrix * overlapMatrixᴴ) i i = 4/5) ∧
      (overlapMatrix * overlapMatrixᴴ) *ᵥ (fun _ ↦ 1) = fun _ ↦ 6/5 := by
  rw [overlapGram]
  refine ⟨fun i ↦ ite_eq_left rfl, ?_⟩
  funext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- The actual common edge-budget direction disproves contraction. -/
lemma overlapMatrix_not_contraction : ¬ ‖overlapMatrix‖ ≤ 1 := by
  intro h
  have hmul := overlapMatrix.l2_opNorm_mulVec (fun _ ↦ 1)
  have hnorm : ‖WithLp.toLp 2 (overlapMatrix *ᵥ (fun _ ↦ 1))‖ ≤
      ‖WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ))‖ :=
    hmul.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm
  simp only [EuclideanSpace.real_norm_sq_eq] at hsq
  change (∑ i : Fin 2, (overlapMatrix *ᵥ (fun _ ↦ 1)) i ^ 2) ≤
    ∑ i : Fin 3, (1 : ℝ)^2 at hsq
  norm_num [Matrix.mulVec, dotProduct, overlapMatrix, Fin.sum_univ_succ] at hsq
  rw [← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2) 5] at hsq
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2/5)]

/-!
## B. Actual phase-locking regression
-/

/-- Consecutive phases have cosine three fifths. -/
noncomputable def overlapAngle : ℝ := Real.arccos (3/5)

private lemma overlapAngle_cos : Real.cos overlapAngle = 3/5 := by
  rw [overlapAngle, Real.cos_arccos] <;> norm_num

private lemma overlapAngle_cos_two : Real.cos (2 * overlapAngle) = -(7/25) := by
  rw [Real.cos_two_mul, overlapAngle_cos]
  norm_num

/-- Real lifts of the four phases. -/
noncomputable def overlapPhases (i : Fin 4) : ℝ := (i.val : ℝ) * overlapAngle

private lemma overlap_delta (i j : Fin 4) :
    overlapPhases j - overlapPhases i =
      ((j.val : ℝ) - i.val) * overlapAngle := by
  unfold overlapPhases
  ring

/-- Positive couplings: unit path stiffness and two bad chords of magnitude two fifths. -/
noncomputable def overlapCoupling (i j : Fin 4) : ℝ :=
  if i.val + 1 = j.val ∨ j.val + 1 = i.val then 5/3
  else if i.val + 2 = j.val ∨ j.val + 2 = i.val then 10/7 else 0

/-- Natural frequencies cancel the sine force at the chosen control phases. -/
noncomputable def overlapNetwork : KuramotoNetwork (Fin 4) where
  frequency := fun i ↦ -(∑ j, overlapCoupling i j *
    Real.sin (overlapPhases j - overlapPhases i))
  coupling := overlapCoupling
  coupling_nonneg := by intro i j; unfold overlapCoupling; split_ifs <;> norm_num
  coupling_symm := by intro i j; fin_cases i <;> fin_cases j <;> norm_num [overlapCoupling]

/-- The selected phases truly lock the actual sine network. -/
lemma overlapNetwork_locked (i : Fin 4) :
    overlapNetwork.phaseVelocity overlapPhases i = 0 := by
  simp [overlapNetwork, phaseVelocity]

/-- Exact actual stiffnesses of the positive path and two negative chords. -/
lemma overlapNetwork_stiffness (i j : Fin 4) (h : i < j) :
    overlapNetwork.stiffness overlapPhases i j =
      if i.val + 1 = j.val then 1
      else if i.val + 2 = j.val then -(2/5) else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [stiffness,overlapNetwork,overlapCoupling,overlap_delta,Real.cos_neg,
      overlapAngle_cos,overlapAngle_cos_two] at *

/-- Exact signed linearized-energy falsifier in the actual phase model. -/
lemma overlapNetwork_negative_energy :
    overlapNetwork.signedEnergy overlapPhases (fun i ↦ (i.val : ℝ)) = -(1/5) := by
  have hpairs : orientedPairs (Fin 4) =
      {(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)} := by decide
  rw [signedEnergy,hpairs]
  norm_num [Finset.sum_insert, overlapNetwork_stiffness]

end ClassicalMechanics.KuramotoNetwork
