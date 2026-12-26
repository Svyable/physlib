/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.POVM

/-!
# No-signalling for local quantum channels

Local encoding on one share of a bipartite state cannot improve remote guessing.

## i. Overview

A sender selects a trace-preserving channel using a classical message. The receiver
applies a fixed channel and a fixed POVM to the other share. The initial joint state
is independent of the message and may be entangled. The receiver has no access to
the sender's output or a record of selected measurement outcomes.

## ii. Key results

* `CPTPMap.traceLeft_prod_apply` computes the receiver's marginal after both channels.
* `POVM.guess_success_le` bounds success by any upper bound on the prior masses.
* `POVM.uniform_guess_success` gives exact chance performance for uniform messages.

## iii. Table of contents

- A. Partial trace of a product map
- B. Remote guessing

## iv. References

The proofs use the matrix units and the product action in `QuantumInfo.Channels.MatrixMap`.
-/

@[expose] public section

/-! ## A. Partial trace of a product map -/

open Kronecker

/-- On a simple tensor, discarding the first factor weights the second by its trace. -/
lemma Matrix.traceLeft_kronecker {U V R : Type*} [Fintype U] [CommRing R]
    (P : Matrix U U R) (Q : Matrix V V R) :
    (P ⊗ₖ Q).traceLeft = P.trace • Q := by
  ext i j
  simp [Matrix.traceLeft, Matrix.trace, Finset.sum_mul]

private lemma traceLeft_zero_matrix {U V R : Type*} [Fintype U] [CommRing R] :
    (0 : Matrix (U × V) (U × V) R).traceLeft = 0 := by
  ext i j
  simp [Matrix.traceLeft]

/-- Discarding the left output commutes with a product map whenever the left map
preserves trace. The right map need only be linear. -/
lemma MatrixMap.IsTracePreserving.traceLeft_kron
    {A B C D R : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq C] [CommRing R]
    {L : MatrixMap A B R} (hL : L.IsTracePreserving) (N : MatrixMap C D R)
    (X : Matrix (A × C) (A × C) R) :
    ((L.kron N) X).traceLeft = N X.traceLeft := by
  induction X using Matrix.induction_on' with
  | h_zero => rw [map_zero, traceLeft_zero_matrix, traceLeft_zero_matrix, map_zero]
  | h_add X Y hx hy => rw [map_add, Matrix.traceLeft_add, hx, hy, Matrix.traceLeft_add, map_add]
  | h_std_basis i j x =>
    obtain ⟨a, c⟩ := i
    obtain ⟨b, d⟩ := j
    rw [← mul_one x, ← Matrix.single_kronecker_single, MatrixMap.kron_map_of_kron_state,
      Matrix.traceLeft_kronecker, Matrix.traceLeft_kronecker, hL _, map_smul]

variable {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

/-- The receiver's reduced state is independent of the sender's local channel,
even for entangled inputs and dimension-changing channels. -/
lemma CPTPMap.traceLeft_prod_apply (L : CPTPMap A B) (N : CPTPMap C D)
    (ρ : MState (A × C)) :
    ((L ⊗ᶜᵖ N) ρ).traceLeft = N ρ.traceLeft := by
  apply MState.ext_m
  exact MatrixMap.IsTracePreserving.traceLeft_kron L.TP N.map ρ.m

/-! ## B. Remote guessing -/

namespace POVM

variable {X : Type*} [Fintype X]

/-- No receiver POVM distinguishes the sender's choice of local channel. -/
lemma measure_traceLeft_prod (M : POVM X D) (L : CPTPMap A B) (N : CPTPMap C D)
    (ρ : MState (A × C)) :
    M.measure ((L ⊗ᶜᵖ N) ρ).traceLeft = M.measure (N ρ.traceLeft) := by
  rw [CPTPMap.traceLeft_prod_apply]

/-- Encoding a message locally cannot beat guessing a most probable message.
The outcome of the receiver's POVM is the guess. -/
lemma guess_success_le (M : POVM X D) (L : X → CPTPMap A B) (N : CPTPMap C D)
    (ρ : MState (A × C)) (p : ProbDistribution X) {q : ℝ} (hq : ∀ x, (p x : ℝ) ≤ q) :
    ∑ x, (p x : ℝ) * (M.measure ((L x ⊗ᶜᵖ N) ρ).traceLeft x : ℝ) ≤ q := by
  simp only [measure_traceLeft_prod]
  calc
    _ ≤ ∑ x, q * (M.measure (N ρ.traceLeft) x : ℝ) :=
      Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right (hq x)
        (M.measure (N ρ.traceLeft) x).2.1
    _ = q := by rw [← Finset.mul_sum, ProbDistribution.normalized, mul_one]

/-- With a uniform prior, every receiver measurement that always returns a guess
succeeds with probability exactly one over the number of possible messages. -/
lemma uniform_guess_success (M : POVM X D) (L : X → CPTPMap A B) (N : CPTPMap C D)
    (ρ : MState (A × C)) :
    (∑ x, (M.measure ((L x ⊗ᶜᵖ N) ρ).traceLeft x : ℝ)) / Fintype.card X =
      1 / (Fintype.card X : ℝ) := by
  simp only [measure_traceLeft_prod, ProbDistribution.normalized]

end POVM
