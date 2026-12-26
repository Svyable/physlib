/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.Steering

/-!
# Guessing with and without a herald

Conditioning on the sender's success can realize any finite classical channel.

## i. Overview

Encode each row of a classical channel as a diagonal density matrix. The sender
uses its binary preparation measurement and the receiver reads the standard basis.
Success has the same probability for every input, so it preserves a uniform prior.
The conditional channel is the prescribed channel. Without the sender's flag, even
the optimal receiver decoder is at chance.

For the identity channel this gives perfect conditional guessing. Identifying the
successful trials requires the sender's record.

## ii. Key results

- `POVM.readBasis_ofClassical` reads a diagonal state.
- `DMChannel.heraldedReadout_eq` realizes every finite channel on success.
- `DMChannel.unflagged_optimalGuessProb` computes performance with no flag.
- `DMChannel.heralded_identity` exhibits perfect conditional decoding.

## iii. Table of contents

- A. Reading the receiver's register
- B. The two guessing experiments

## iv. References

* None.

-/

@[expose] public section

noncomputable section

open scoped ComplexOrder

namespace POVM

/-! ## A. Reading the receiver's register -/

variable (D : Type*) [Fintype D] [DecidableEq D]

/-- The rank-one projector for basis outcome `i`. -/
def basisEffect (i : D) : HermitianMat D ℂ :=
  ⟨Matrix.single i i (1 : ℂ),
    ((Matrix.PosSemidef.stdBasisMatrix_iff_eq i i (zero_lt_one' ℂ)).2 rfl).1⟩

/-- Projective measurement in the computational basis. -/
def readBasis : POVM D D where
  mats := basisEffect D
  nonneg i := HermitianMat.zero_le_iff.mpr
    ((Matrix.PosSemidef.stdBasisMatrix_iff_eq i i (zero_lt_one' ℂ)).2 rfl)
  normalized := HermitianMat.ext
    ((HermitianMat.mat_finset_sum (basisEffect D) Finset.univ).trans
      (Matrix.sum_single_one (m := D) (α := ℂ)))

/-- A diagonal state returns the original distribution. -/
lemma readBasis_ofClassical (p : ProbDistribution D) :
    (readBasis D).measure (MState.ofClassical p) = p := by
  apply ProbDistribution.ext
  intro i
  apply Prob.ext
  change (Matrix.single i i (1 : ℂ) *
    Matrix.diagonal (fun j => ((p j : ℝ) : ℂ))).trace.re = (p i : ℝ)
  rw [Matrix.trace_single_mul, one_smul, Matrix.diagonal_apply_eq, Complex.ofReal_re]

end POVM

namespace DMChannel

/-! ## B. The two guessing experiments -/

variable {I D : Type*} [Fintype D] [DecidableEq D] (C : DMChannel I D)

/-- Input-dependent binary settings implementing the rows of a channel. -/
def preparationSetting (i : I) : POVM Bool D :=
  (MState.ofClassical (C.symb_dist i)).preparationPOVM

variable [Nonempty D]

/-- The probability of the herald is independent of the chosen input. -/
lemma preparationSetting_weight (i : I) :
    (C.preparationSetting i).steeredPair.outcomeWeight true = (Fintype.card D : ℝ)⁻¹ :=
  (MState.ofClassical (C.symb_dist i)).preparation_weight

lemma preparationSetting_pos (i : I) :
    0 < (C.preparationSetting i).steeredPair.outcomeWeight true := by
  rw [preparationSetting_weight]
  positivity

/-- Receiver outcomes restricted to trials with sender flag `true`. -/
def heraldedReadout : DMChannel I D where
  symb_dist i := (POVM.readBasis D).measure
    ((C.preparationSetting i).steeredPair.conditionalRight true (C.preparationSetting_pos i))

/-- The conditional output law realizes every row of the requested channel. -/
lemma heraldedReadout_eq : C.heraldedReadout = C := by
  have h (i : I) : C.heraldedReadout.symb_dist i = C.symb_dist i := by
    obtain ⟨hp, he⟩ := (MState.ofClassical (C.symb_dist i)).heralded_preparation
    exact (congrArg (POVM.readBasis D).measure he).trans (POVM.readBasis_ofClassical D _)
  exact congrArg (fun f => (⟨f⟩ : DMChannel I D)) (funext h)

/-- The receiver without access to the success flag may choose any fixed measurement. -/
lemma unflagged_optimalGuessProb [Fintype I] [Nonempty I] {O : Type*} [Fintype O]
    (E : POVM O D) :
    (E.remoteChannel (MState.pure (Ket.MES D)) (fun i => (C.preparationSetting i).steeringMap)
      (CPTPMap.id (dIn := D))).optimalGuessProb = 1 / (Fintype.card I : ℝ) :=
  POVM.optimalGuessProb_steering E C.preparationSetting

/-- With matching input and output alphabets, the identity decoder succeeds with
certainty on the heralded trials of the identity channel. -/
lemma heralded_identity :
    (⟨fun i => ProbDistribution.constant i⟩ : DMChannel D D).heraldedReadout.guessProb id = 1 := by
  rw [heraldedReadout_eq]
  simp [guessProb]

end DMChannel
