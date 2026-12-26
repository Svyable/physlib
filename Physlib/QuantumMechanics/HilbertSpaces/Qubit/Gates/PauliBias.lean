/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.ProbabilisticTheory.CStarAlgebra.AnticommutingBias
public import Physlib.QuantumMechanics.HilbertSpaces.DensityOperator
public import Physlib.QuantumMechanics.HilbertSpaces.Qubit.Gates.Pauli

/-!
# State bias for qubit Pauli observables

## i. Overview

The abstract anticommuting-observable bias bound applies to genuine
density operators on the existing Physlib qubit Hilbert space.

## ii. Key results

- `pauli_bias_ball`: the three Pauli means of a density operator lie in the unit ball.

## iii. Table of contents

- A. Qubit density operators

## iv. References

- See the Pauli gates and C⋆-algebra anticommuting bias modules.
-/

@[expose] public section

namespace QuantumMechanics

open ProbabilisticTheory

/-! ## A. Qubit density operators -/

/-- The three nonidentity Pauli observables, with existing self-adjointness proof. -/
noncomputable def pauliObservable (i : Fin 3) : selfAdjoint (𝓑(Qubit)) :=
  ⟨Qubit.pauli i.succ, Qubit.isSelfAdjoint_pauli i.succ⟩

/-- A density operator's Pauli bias vector lies in the closed Euclidean unit ball. -/
lemma pauli_bias_ball (ρ : DensityOperator Qubit) :
    ∑ i : Fin 3, (ρ.toState (pauliObservable i)) ^ 2 ≤ 1 := by
  apply State.sum_sq_le_one_of_anticommuting ρ.toState pauliObservable
  · intro i
    exact Qubit.pauli_mul_self i.succ
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals
      first
      | exact (hij rfl).elim
      | change Qubit.pauli 1 * Qubit.pauli 2 + Qubit.pauli 2 * Qubit.pauli 1 = 0
        rw [Qubit.pauli_two_mul_pauli_one, add_neg_cancel]
      | change Qubit.pauli 2 * Qubit.pauli 1 + Qubit.pauli 1 * Qubit.pauli 2 = 0
        rw [Qubit.pauli_two_mul_pauli_one, neg_add_cancel]
      | change Qubit.pauli 1 * Qubit.pauli 3 + Qubit.pauli 3 * Qubit.pauli 1 = 0
        rw [Qubit.pauli_three_mul_pauli_one, add_neg_cancel]
      | change Qubit.pauli 3 * Qubit.pauli 1 + Qubit.pauli 1 * Qubit.pauli 3 = 0
        rw [Qubit.pauli_three_mul_pauli_one, neg_add_cancel]
      | change Qubit.pauli 2 * Qubit.pauli 3 + Qubit.pauli 3 * Qubit.pauli 2 = 0
        rw [Qubit.pauli_three_mul_pauli_two, add_neg_cancel]
      | change Qubit.pauli 3 * Qubit.pauli 2 + Qubit.pauli 2 * Qubit.pauli 3 = 0
        rw [Qubit.pauli_three_mul_pauli_two, neg_add_cancel]

end QuantumMechanics
