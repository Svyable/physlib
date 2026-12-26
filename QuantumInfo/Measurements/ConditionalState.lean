/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.RemoteCalibration

/-!
# Conditioning on a local outcome

A diagonal block of a bipartite density matrix describes an unnormalized remote state.

## i. Overview

Read the first register in its computational basis. Its outcome weight is the trace of
the corresponding block. Only a positive weight gives a conditional state. Discarding
the outcome adds the blocks, including the zero blocks for impossible outcomes.

## ii. Key results

- `MState.conditionalRight_eq` identifies the normalized state on a specified branch.
- `CPTPMap.sum_rightBlock_prod` proves no-signalling after averaging over outcomes.

## iii. Table of contents

- A. Conditional states
- B. Discarding the outcome

## iv. References

* None.

-/

@[expose] public section

noncomputable section

open scoped ComplexOrder

namespace MState

variable {X D : Type*} [Fintype X] [Fintype D] [DecidableEq X] [DecidableEq D]
  (ρ : MState (X × D)) (x : X)

/-! ## A. Conditional states -/

/-- The right system's unnormalized state for outcome `x` on the left. -/
def rightBlock : HermitianMat D ℂ :=
  ⟨ρ.m.submatrix (Prod.mk x) (Prod.mk x), (ρ.psd.submatrix (Prod.mk x)).1⟩

lemma rightBlock_nonneg : 0 ≤ ρ.rightBlock x :=
  HermitianMat.zero_le_iff.mpr (ρ.psd.submatrix (Prod.mk x))

/-- Born weight of the outcome in the first register. -/
def outcomeWeight : ℝ := (ρ.rightBlock x).trace

/-- An impossible outcome contributes the zero matrix. -/
lemma outcomeWeight_eq_zero_iff : ρ.outcomeWeight x = 0 ↔ ρ.rightBlock x = 0 := by
  constructor
  · intro h
    by_contra hn
    exact (HermitianMat.trace_pos ((ρ.rightBlock_nonneg x).lt_of_ne' hn)).ne' h
  · intro h
    rw [outcomeWeight, h, HermitianMat.trace_zero]

/-- The remote state given the observed outcome. Zero probability branches are excluded. -/
def conditionalRight (h : 0 < ρ.outcomeWeight x) : MState D where
  M := (ρ.outcomeWeight x)⁻¹ • ρ.rightBlock x
  nonneg := smul_nonneg (inv_nonneg.mpr h.le) (ρ.rightBlock_nonneg x)
  tr := by
    rw [HermitianMat.trace_smul]
    exact inv_mul_cancel₀ h.ne'

/-- Multiplying the normalized state by the outcome weight recovers its block. -/
lemma outcomeWeight_smul_conditionalRight (h : 0 < ρ.outcomeWeight x) :
    ρ.outcomeWeight x • (ρ.conditionalRight x h).M = ρ.rightBlock x := by
  exact smul_inv_smul₀ h.ne' _

lemma outcomeWeight_of_rightBlock {p : ℝ} {σ : MState D}
    (h : ρ.rightBlock x = p • σ.M) : ρ.outcomeWeight x = p := by
  rw [outcomeWeight, h, HermitianMat.trace_smul, σ.tr, mul_one]

/-- A factorization into probability times density matrix certifies preparation. -/
lemma conditionalRight_eq {p : ℝ} {σ : MState D} (h : ρ.rightBlock x = p • σ.M)
    (hp : 0 < ρ.outcomeWeight x) : ρ.conditionalRight x hp = σ := by
  apply MState.ext
  apply smul_right_injective _ hp.ne'
  exact (ρ.outcomeWeight_smul_conditionalRight x hp).trans (by
    rw [ρ.outcomeWeight_of_rightBlock x h, h])

/-! ## B. Discarding the outcome -/

/-- Forgetting the left outcome recovers the partial trace. -/
lemma sum_rightBlock : ∑ x, ρ.rightBlock x = ρ.traceLeft.M := by
  apply HermitianMat.ext
  rw [HermitianMat.mat_finset_sum]
  exact Matrix.ext fun i j => by rw [Matrix.sum_apply]; rfl

end MState

/-- The unconditioned state is independent of the sender's channel, including when
the receiver first applies a fixed channel of its own. -/
lemma CPTPMap.sum_rightBlock_prod {A X B D : Type*} [Fintype A] [Fintype X] [Fintype B]
    [Fintype D] [DecidableEq A] [DecidableEq X] [DecidableEq B] [DecidableEq D]
    (L : CPTPMap A X) (N : CPTPMap B D) (ρ : MState (A × B)) :
    ∑ x, ((L ⊗ᶜᵖ N) ρ).rightBlock x = (N ρ.traceLeft).M := by
  rw [MState.sum_rightBlock, CPTPMap.traceLeft_prod_apply]
