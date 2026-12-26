/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.ClassicalInfo.Guessing
public import QuantumInfo.Measurements.POVM

/-!
# No-signalling and guessing a local operation

A measurement on one subsystem gives no advantage in guessing which channel was applied
to the other subsystem.

## i. Overview

Two laboratories share a fixed joint state, possibly entangled. A uniformly chosen label
selects a channel acting on the first subsystem. The second laboratory measures its own
subsystem without receiving the first laboratory's output. Its outcome distribution is
independent of the label.

Trace preservation matters. Conditioning on a particular outcome on the first subsystem
would describe a different experiment.

## ii. Key results

- `MatrixMap.IsTracePreserving.traceLeft_kron_id` gives the partial trace identity.
- `CPTPMap.traceLeft_prod_id` gives the corresponding equality of reduced states.
- `POVM.optimalGuessProb_remoteChannel` computes the best success probability.
- `POVM.rankScore_remoteChannel` gives the expected score for any ranking rule.

## iii. Table of contents

- A. Partial trace after a local operation
- B. Guessing from a local measurement

## iv. References

* None.

-/

@[expose] public section

noncomputable section

/-! ## A. Partial trace after a local operation -/

namespace MatrixMap

variable {A B D R : Type*} [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq D]
  [CommSemiring R]

/-- Discarding the output of a local trace-preserving map leaves the other subsystem
unchanged. The linear identity holds for every joint matrix. -/
lemma IsTracePreserving.traceLeft_kron_id {M : MatrixMap A B R} (h : M.IsTracePreserving)
    (X : Matrix (A × D) (A × D) R) :
    ((M ⊗ₖₘ MatrixMap.id D R) X).traceLeft = X.traceLeft := by
  have ht (a a' : A) : ∑ b, M (Matrix.single a a' 1) b b = if a = a' then 1 else 0 := by
    refine (h _).trans ?_
    split_ifs with ha
    · subst a'
      exact Matrix.trace_single_eq_same _ _
    · exact Matrix.trace_single_eq_of_ne _ _ _ ha
  ext i j
  simp only [Matrix.traceLeft, Matrix.of_apply, kron_def, MatrixMap.id, LinearMap.id_apply,
    Matrix.single_apply, ite_and, mul_ite, mul_zero, mul_one, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, ht]

end MatrixMap

variable {A B D : Type*} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]

/-- The reduced state of the untouched subsystem is invariant under any local channel. -/
lemma CPTPMap.traceLeft_prod_id (Λ : CPTPMap A B) (ρ : MState (A × D)) :
    ((Λ ⊗ᶜᵖ CPTPMap.id (dIn := D)) ρ).traceLeft = ρ.traceLeft := by
  apply MState.ext_m
  exact Λ.IsTracePreserving.traceLeft_kron_id ρ.m

/-! ## B. Guessing from a local measurement -/

namespace POVM

variable {I O : Type*} [Fintype O] (E : POVM O D)
  (ρ : MState (A × D)) (Λ : I → CPTPMap A B)

/-- Classical channel from the first laboratory's choice to the second laboratory's
measurement outcome, with the first output discarded. -/
def remoteChannel : DMChannel I O where
  symb_dist i := E.measure (((Λ i) ⊗ᶜᵖ CPTPMap.id (dIn := D)) ρ).traceLeft

/-- The observed outcome has the same law as in the absence of a remote operation. -/
lemma remoteChannel_symb_dist (i : I) :
    (E.remoteChannel ρ Λ).symb_dist i = E.measure ρ.traceLeft := by
  simp only [remoteChannel, CPTPMap.traceLeft_prod_id]

variable [Fintype I] [Nonempty I]

/-- Even the optimal local decoder has only the uniform prior success probability. -/
lemma optimalGuessProb_remoteChannel :
    (E.remoteChannel ρ Λ).optimalGuessProb = 1 / (Fintype.card I : ℝ) := by
  exact (DMChannel.optimalGuessProb_eq_iff _).mpr fun i j =>
    (E.remoteChannel_symb_dist ρ Λ i).trans (E.remoteChannel_symb_dist ρ Λ j).symm

/-- A ranking based on the local outcome has the uniform mean score. -/
lemma rankScore_remoteChannel {R : Type*} [Fintype R] (order : O → R ≃ I) (score : R → ℝ) :
    (E.remoteChannel ρ Λ).rankScore order score = (∑ r, score r) / (Fintype.card I : ℝ) := by
  exact DMChannel.rankScore_eq_of_constant _ order score fun i j =>
    (E.remoteChannel_symb_dist ρ Λ i).trans (E.remoteChannel_symb_dist ρ Λ j).symm

end POVM
