/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.SpaceAndTime.Time.Derivatives
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# The Kuramoto model on a finite network

## i. Overview

The Kuramoto model describes a population of phase oscillators with sine coupling.
We use real lifts of angular phases, in radians, and symmetric nonnegative coupling weights.
This model describes phase dynamics, not mechanical positions or collision avoidance.

## ii. Key results

- `phaseVelocity_shift`: common-origin invariance of the vector field.
- `sum_phaseVelocity`: cancellation of symmetric pair interactions.
- `totalPhase_deriv`: the exact total-phase law for differentiable trajectories.

## iii. Table of contents

- A. Model data and equation of motion
- B. Angular velocity conservation

## iv. References

* Dörfler, Chertkov and Bullo, Synchronization in complex oscillator networks and smart grids,
  PNAS 110 (2013), 2005–2010, [arXiv:1208.0045](https://arxiv.org/abs/1208.0045).
  [ref: dorfler2013synchronization]
-/

@[expose] public section

namespace ClassicalMechanics

open Time
open scoped BigOperators

/-!
## A. Model data and equation of motion
-/

/-- The natural angular frequencies and symmetric nonnegative pair coupling
of a population of phase oscillators. Couplings are not normalized by the
population size; any such normalization is included in the weights. -/
structure KuramotoNetwork (ι : Type) where
  /-- Natural frequencies. -/
  frequency : ι → ℝ
  /-- Coupling strengths. -/
  coupling : ι → ι → ℝ
  /-- The coupling is nonnegative. -/
  coupling_nonneg : ∀ i j, 0 ≤ coupling i j
  /-- The interaction is symmetric. -/
  coupling_symm : ∀ i j, coupling i j = coupling j i

namespace KuramotoNetwork

variable {ι : Type} [Fintype ι] (S : KuramotoNetwork ι)

/-- The right-hand side of the Kuramoto phase equation. -/
noncomputable def phaseVelocity (θ : ι → ℝ) (i : ι) : ℝ :=
  S.frequency i + ∑ j, S.coupling i j * Real.sin (θ j - θ i)

/-- A differentiable trajectory solves the Kuramoto equations. -/
def EquationOfMotion (θ : Time → ι → ℝ) : Prop :=
  ∀ t i, DifferentiableAt ℝ (fun s => θ s i) t ∧
    ∂ₜ (fun s => θ s i) t = S.phaseVelocity (θ t) i

/-!
## B. Angular velocity conservation
-/

/-- Changing the common phase origin does not change the velocity. -/
lemma phaseVelocity_shift (θ : ι → ℝ) (c : ℝ) (i : ι) :
    S.phaseVelocity (fun j => θ j + c) i = S.phaseVelocity θ i := by
  unfold phaseVelocity
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [show θ j + c - (θ i + c) = θ j - θ i by ring]

/-- Each interaction cancels its reverse in the total angular velocity. -/
lemma sum_phaseVelocity (θ : ι → ℝ) :
    (∑ i, S.phaseVelocity θ i) = ∑ i, S.frequency i := by
  let z : ℝ := ∑ i, ∑ j, S.coupling i j * Real.sin (θ j - θ i)
  have h : z = -z := by
    calc
      z = ∑ j, ∑ i, S.coupling i j * Real.sin (θ j - θ i) := Finset.sum_comm
      _ = ∑ j, ∑ i, -(S.coupling j i * Real.sin (θ i - θ j)) := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        have hs : Real.sin (θ j-θ i) = -Real.sin (θ i-θ j) := by
          rw [← Real.sin_neg, neg_sub]
        rw [S.coupling_symm i j, hs]
        ring
      _ = -z := by simp [z, Finset.sum_neg_distrib]
  have hz : z = 0 := by linarith
  unfold phaseVelocity
  rw [Finset.sum_add_distrib]
  change (∑ i, S.frequency i) + z = ∑ i, S.frequency i
  rw [hz, add_zero]

/-- Along every solution the derivative of total lifted phase equals
the sum of the natural angular frequencies. -/
lemma totalPhase_deriv {θ : Time → ι → ℝ} (hθ : S.EquationOfMotion θ) (t : Time) :
    ∂ₜ (fun s => ∑ i, θ s i) t = ∑ i, S.frequency i := by
  rw [Time.deriv_fun_sum Finset.univ (fun i s => θ s i) (fun i _ => (hθ t i).1)]
  calc
    _ = ∑ i, S.phaseVelocity (θ t) i :=
      Finset.sum_congr rfl fun i _ => (hθ t i).2
    _ = _ := S.sum_phaseVelocity _

end KuramotoNetwork
end ClassicalMechanics
