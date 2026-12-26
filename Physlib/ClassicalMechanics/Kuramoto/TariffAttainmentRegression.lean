/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.ClassicalMechanics.Kuramoto.TariffAttainment
public import Mathlib.Tactic.FinCases

/-!
# Boundary controls for positive supervector attainment

Zero and disconnected blocks are included in the finite support argument.

## i. Overview

The zero matrix and empty index set have zero optimum. A
disconnected positive matrix has a unit isolated block and a
smaller nonnegative block. The whole matrix has norm one and
has a strictly positive supervector at that norm, but no
strictly positive eigenvector at eigenvalue one.

## ii. Key results

- `zero_matrix_positiveRowBound`: zero boundary.
- `empty_index_optimalRowBound`: empty boundary.
- `disconnectedBlock_norm`: exact unit norm.
- `disconnectedBlock_no_positive_eigenvector`: a single top mode is insufficient.
- `disconnectedBlock_uniform_supervector`: attained positive supervector.

## iii. Table of contents

- A. Zero and empty boundary
- B. Disconnected block control

## iv. References

The maximal-support augmentation theorem is in
`Physlib.ClassicalMechanics.Kuramoto.TariffAttainment`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace ClassicalMechanics.KuramotoNetwork

/-!
## A. Zero and empty boundary
-/

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Uniform positive weights certify exactly zero for the zero matrix. -/
lemma zero_matrix_positiveRowBound :
    (0 : ℝ) ∈ positiveRowBounds (0 : Matrix n n ℝ) := by
  refine ⟨le_rfl,fun _ ↦ 1,fun _ ↦ zero_lt_one,fun i ↦ ?_⟩
  simp [weightedRowTariff]

/-- An empty index set has the attained nonnegative optimum zero. -/
lemma empty_index_optimalRowBound [IsEmpty n] (A : Matrix n n ℝ) :
    sInf (positiveRowBounds A) = 0 := by
  have hA : A = 0 := by ext i j; exact isEmptyElim i
  rw [hA]
  have hb : BddBelow (positiveRowBounds (0 : Matrix n n ℝ)) :=
    ⟨0,fun _ h ↦ h.1⟩
  exact le_antisymm (csInf_le hb zero_matrix_positiveRowBound)
    (le_csInf ⟨0,zero_matrix_positiveRowBound⟩ fun _ h ↦ h.1)

/-!
## B. Disconnected block control
-/

/-- Unit isolated block and smaller rank-one nonnegative block. -/
noncomputable def disconnectedBlock : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j ↦ if i = 0 then (if j = 0 then 1 else 0)
    else if j = 0 then 0 else if i = 1 then (if j = 1 then 2/5 else 1/5)
    else if j = 1 then 1/5 else 1/10

private lemma disconnectedBlock_hermitian : disconnectedBlock.IsHermitian := by
  change disconnectedBlockᴴ = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [disconnectedBlock,Matrix.conjTranspose_apply]

private lemma disconnectedBlock_nonneg (i j : Fin 3) :
    0 ≤ disconnectedBlock i j := by
  fin_cases i <;> fin_cases j <;> norm_num [disconnectedBlock]

/-- The whole disconnected block has norm exactly one. -/
lemma disconnectedBlock_norm : ‖disconnectedBlock‖ = 1 := by
  have hle := norm_le_of_weightedRows disconnectedBlock disconnectedBlock_hermitian
    (fun i ↦ disconnectedBlock_nonneg i i) (fun _ ↦ 1)
    (fun _ ↦ zero_lt_one) 1 zero_le_one (fun i ↦ by
      rw [weightedRowTariff_eq_mulVec_div disconnectedBlock _ (fun _ ↦ zero_lt_one)
        disconnectedBlock_nonneg i]
      fin_cases i <;>
        norm_num [disconnectedBlock,Matrix.mulVec,dotProduct,Fin.sum_univ_succ])
  refine le_antisymm hle ?_
  let x : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hx : disconnectedBlock *ᵥ x = x := by
    funext i
    fin_cases i <;> norm_num [disconnectedBlock,x,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  have hxn : 0 < ‖WithLp.toLp 2 x‖ := by
    apply norm_pos_iff.mpr
    intro h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) h
    change x 0 = 0 at h0
    norm_num [x] at h0
  have h := disconnectedBlock.l2_opNorm_mulVec x
  rw [hx] at h
  by_contra! hn
  have hlt := mul_lt_mul_of_pos_right hn hxn
  rw [one_mul] at hlt
  exact (not_lt_of_ge h) hlt

/-- There is no strictly positive eigenvector at the optimal spectral endpoint. -/
lemma disconnectedBlock_no_positive_eigenvector :
    ¬ ∃ v : Fin 3 → ℝ, (∀ i, 0 < v i) ∧ disconnectedBlock *ᵥ v = v := by
  rintro ⟨v,hv,h⟩
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  norm_num [disconnectedBlock,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] at h1 h2
  linarith [hv 1,hv 2]

/-- Nevertheless the all-ones vector is a strictly positive supervector at the norm. -/
lemma disconnectedBlock_uniform_supervector :
    (∀ _ : Fin 3, (0 : ℝ) < 1) ∧
      ∀ i, (disconnectedBlock *ᵥ (fun _ ↦ 1)) i ≤ ‖disconnectedBlock‖ * 1 := by
  rw [disconnectedBlock_norm]
  refine ⟨fun _ ↦ zero_lt_one,fun i ↦ ?_⟩
  fin_cases i <;>
    norm_num [disconnectedBlock,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

end ClassicalMechanics.KuramotoNetwork
