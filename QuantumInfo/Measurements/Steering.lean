/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.ConditionalState

/-!
# Remote preparation from a maximally entangled pair

A binary local measurement can prepare any specified density matrix on the other system
with probability equal to the reciprocal dimension.

## i. Overview

We use the desired receiver effects as the diagonal blocks of a Choi matrix.
This convention implements the transposed measurement on the sender. The output
register records its outcome. On a maximally entangled input, the corresponding
remote block is the effect divided by the dimension.

A label may select any such measurement. The receiver without the outcome gets
the same state for every label, so even the optimal decoder performs at chance.

## ii. Key results

- `POVM.steeredPair_rightBlock` computes every branch.
- `MState.heralded_preparation` prepares an arbitrary mixed state on success.
- `POVM.optimalGuessProb_steering` bounds guessing without the outcome.

## iii. Table of contents

- A. A channel with a classical output
- B. Remote states and unconditional guessing
- C. Preparation of a specified state

## iv. References

* None.

-/

@[expose] public section

noncomputable section

open scoped ComplexOrder Kronecker

namespace POVM

variable {X D : Type*} [Fintype X] [Fintype D] [DecidableEq X] [DecidableEq D]
  (F : POVM X D)

/-! ## A. A channel with a classical output -/

/-- The Choi matrix of the measurement with transposed effects and a classical flag. -/
def flagChoi : Matrix (X × D) (X × D) ℂ :=
  ∑ x, Matrix.single x x (1 : ℂ) ⊗ₖ (F.mats x).mat

lemma flagChoi_posSemidef : F.flagChoi.PosSemidef := by
  apply Matrix.posSemidef_sum
  intro x _
  exact ((Matrix.PosSemidef.stdBasisMatrix_iff_eq x x (zero_lt_one' ℂ)).2 rfl).kronecker
    (HermitianMat.zero_le_iff.mp (F.nonneg x))

lemma flagChoi_apply (x : X) (i j : D) :
    F.flagChoi (x, i) (x, j) = (F.mats x).mat i j := by
  simp [flagChoi, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, ite_mul]

lemma traceLeft_flagChoi : F.flagChoi.traceLeft = 1 := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.traceLeft, Matrix.of_apply, flagChoi_apply]
  rw [← Matrix.sum_apply, ← HermitianMat.mat_finset_sum, F.normalized]
  rfl

/-- Local channel implementing the transposed POVM, with outcome in the first register. -/
def steeringMap : CPTPMap D X :=
  CPTPMap.CPTP_of_choi_PSD_Tr F.flagChoi_posSemidef F.traceLeft_flagChoi

/-! ## B. Remote states and unconditional guessing -/

variable [Nonempty D]

/-- Joint state of the flag and the receiver following the sender's measurement. -/
def steeredPair : MState (X × D) :=
  (F.steeringMap ⊗ᶜᵖ CPTPMap.id (dIn := D)) (MState.pure (Ket.MES D))

/-- The Choi state identity in the normalization used by the shared pair. -/
lemma flagChoi_eq : F.flagChoi = (Fintype.card D : ℂ) • F.steeredPair.m := by
  have h : F.steeringMap.choi = F.flagChoi := by
    rw [steeringMap, CPTPMap.choi_of_CPTP_of_choi]
  exact h.symm.trans (MatrixMap.choi_matrix_state_rep F.steeringMap.map)

/-- Every unnormalized conditional state is the corresponding effect divided by dimension. -/
lemma steeredPair_rightBlock (x : X) :
    F.steeredPair.rightBlock x = (Fintype.card D : ℝ)⁻¹ • F.mats x := by
  have hd : (Fintype.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply HermitianMat.ext
  apply Matrix.ext
  intro i j
  change F.steeredPair.m (x, i) (x, j) = ((Fintype.card D : ℝ)⁻¹ • (F.mats x).mat) i j
  rw [Matrix.smul_apply, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    ← F.flagChoi_apply, F.flagChoi_eq, Matrix.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hd]

/-- Discarding the flag removes all dependence on the chosen measurement. -/
lemma sum_steeredPair_rightBlock :
    ∑ x, F.steeredPair.rightBlock x = (Fintype.card D : ℝ)⁻¹ • (1 : HermitianMat D ℂ) := by
  simp_rw [steeredPair_rightBlock, ← Finset.smul_sum, F.normalized]

/-- The receiver can make any fixed local measurement and use any decoder. The hidden
uniform label chooses the sender's setting, and is distinct from the random outcome. -/
lemma optimalGuessProb_steering {I O : Type*} [Fintype I] [Nonempty I] [Fintype O]
    (E : POVM O D) (settings : I → POVM X D) :
    (E.remoteChannel (MState.pure (Ket.MES D)) (fun i => (settings i).steeringMap)
      (CPTPMap.id (dIn := D))).optimalGuessProb = 1 / (Fintype.card I : ℝ) :=
  E.optimalGuessProb_remoteChannel _ _ _

end POVM

/-! ## C. Preparation of a specified state -/

namespace MState

variable {D : Type*} [Fintype D] [DecidableEq D] (σ : MState D)

/-- Success effect `σ` and its complementary failure effect. -/
def preparationPOVM : POVM Bool D where
  mats b := if b then σ.M else 1 - σ.M
  nonneg := by
    intro b
    cases b
    · exact sub_nonneg.mpr σ.le_one
    · exact σ.nonneg
  normalized := by simp [Fintype.sum_bool]

variable [Nonempty D]

/-- The success flag occurs with reciprocal dimension probability for every target. -/
lemma preparation_weight :
    σ.preparationPOVM.steeredPair.outcomeWeight true = (Fintype.card D : ℝ)⁻¹ :=
  outcomeWeight_of_rightBlock _ _ (σ := σ) (σ.preparationPOVM.steeredPair_rightBlock true)

/-- A positive-probability success prepares the specified target exactly. -/
lemma heralded_preparation :
    ∃ h : 0 < σ.preparationPOVM.steeredPair.outcomeWeight true,
      σ.preparationPOVM.steeredPair.conditionalRight true h = σ := by
  have hp : 0 < σ.preparationPOVM.steeredPair.outcomeWeight true := by
    rw [preparation_weight]
    positivity
  exact ⟨hp, conditionalRight_eq _ _ (σ := σ) (σ.preparationPOVM.steeredPair_rightBlock true) hp⟩

end MState
