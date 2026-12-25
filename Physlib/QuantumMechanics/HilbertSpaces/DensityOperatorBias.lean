/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.ProbabilisticTheory.CStarAlgebra.EffectiveAnticommutator
public import Physlib.QuantumMechanics.HilbertSpaces.DensityOperator

/-!
# Effective anticommutators for density operators

## i. Overview

A genuine density operator satisfies the effective anticommutator row-sum
certificate on a finite family of bounded self-adjoint operators.

## ii. Key results

- `density_bias_of_rowSum`: a trace-expectation bound using measured mixed moments.

## iii. Table of contents

- A. Density operator certificate

## iv. References

- See the effective anticommutator and density operator modules.
-/

@[expose] public section

namespace QuantumMechanics

open scoped BigOperators
open ProbabilisticTheory

/-! ## A. Density operator certificate -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The density operator trace-expectation vector satisfies the absolute
effective second-moment row bound, no exact anticommutation required. -/
lemma density_bias_of_rowSum (ρ : DensityOperator H)
    {ι : Type*} [Fintype ι] (a : ι → selfAdjoint (𝓑(H))) (c : ℝ) (hc : 0 ≤ c)
    (hcap : ∀ i, ∑ j, |(ρ.val.mulRight ((a i : 𝓑(H)) * (a j : 𝓑(H)))).trace.re| ≤ c) :
    ∑ i, ((ρ.val.mulRight (a i : 𝓑(H))).trace.re)^2 ≤ c := by
  have h := ρ.toState.sum_sq_le_of_effectiveGram_rowSum a c hc (by
    intro i
    simpa only [State.effectiveGram, Matrix.of_apply, DensityOperator.extend_toState] using hcap i)
  have hm (i : ι) : ρ.toState (a i) = (ρ.val.mulRight (a i : 𝓑(H))).trace.re :=
    DensityOperator.toState_apply ρ (a i)
  simpa only [hm] using h

end QuantumMechanics
