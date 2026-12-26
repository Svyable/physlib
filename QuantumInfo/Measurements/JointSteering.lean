/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.ThreeAxisSteering

/-!
# Joint blocks for two binary settings

Two binary qubit assemblages share a finite ensemble exactly when they have a positive joint table.

## i. Overview

Given a hidden label, sample its two response laws independently. Each joint
outcome then has a positive subnormalized receiver state. Conversely take the
four joint outcomes as labels, with probability equal to the trace of each block.
A vanishing block gets zero probability and needs no division by zero.

## ii. Key results

- `Steering.joint_of_hidden` turns stochastic responses into positive blocks.
- `Steering.hidden_of_joint` constructs a four-label ensemble with deterministic reports.

## iii. Table of contents

- A. Coupling responses
- B. Normalizing joint blocks

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

variable {B C : Bool → HermitianMat Qubit ℂ}

/-! ## A. Coupling responses -/

/-- A positive joint table with prescribed row and column sums. -/
def JointBlocks (B C : Bool → HermitianMat Qubit ℂ) : Prop :=
  ∃ J : Bool → Bool → HermitianMat Qubit ℂ,
    (∀ i j, 0 ≤ J i j) ∧ (∀ i, J i true + J i false = B i) ∧
    (∀ j, J true j + J false j = C j)

/-- Any pair of response kernels can be coupled independently given the hidden label. -/
lemma joint_of_hidden {I : Type*} [Fintype I] (h : HiddenPair I B C) : JointBlocks B C := by
  obtain ⟨e, r, s, rfl, rfl⟩ := h
  have hn (p : ProbDistribution Bool) : (p true : ℝ) + (p false : ℝ) = 1 := by
    simpa using p.normalized
  refine ⟨fun i j => ∑ k, (mass e r k i * (s k j : ℝ)) • (e.states k).M, ?_, ?_, ?_⟩
  · intro i j
    exact Finset.sum_nonneg fun k _ =>
      smul_nonneg (mul_nonneg (mass_nonneg e r k i) (s k j).2.1) (e.states k).nonneg
  · intro i
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← add_smul, ← mul_add, hn, mul_one]
  · intro j
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold mass
    rw [← add_smul, ← add_mul, ← mul_add, hn, mul_one]

/-! ## B. Normalizing joint blocks -/

/-- Normalize a positive block, assigning the uniform state to any zero-weight label. -/
def blockState (T : HermitianMat Qubit ℂ) (h : 0 ≤ T) : MState Qubit :=
  if hp : 0 < T.trace then
    { M := T.trace⁻¹ • T
      nonneg := smul_nonneg (inv_nonneg.mpr hp.le) h
      tr := by rw [HermitianMat.trace_smul]; exact inv_mul_cancel₀ hp.ne' }
  else MState.uniform

lemma blockState_spec (T : HermitianMat Qubit ℂ) (h : 0 ≤ T) :
    T.trace • (blockState T h).M = T := by
  unfold blockState
  split
  · rename_i hp
    exact smul_inv_smul₀ hp.ne' _
  · rename_i hp
    have hz : T = 0 := by
      by_contra hn
      exact hp (HermitianMat.trace_pos (h.lt_of_ne' hn))
    rw [hz, HermitianMat.trace_zero, zero_smul]

/-- A normalized positive table yields a four-label hidden ensemble. The two reports
read the first and second coordinates of its label. -/
lemma hidden_of_joint (h : JointBlocks B C) (ht : (B true + B false).trace = 1) :
    HiddenPair (Bool × Bool) B C := by
  obtain ⟨J, hj, hr, hc⟩ := h
  let w : Bool × Bool → ℝ := fun k => (J k.1 k.2).trace
  have hw : ∑ k, w k = 1 := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, w, ← HermitianMat.trace_add, hr, ht]
  let e : MEnsemble Qubit (Bool × Bool) := ⟨fun k => blockState (J k.1 k.2) (hj _ _),
    ProbDistribution.mk' w (fun k => HermitianMat.trace_nonneg (hj k.1 k.2)) hw⟩
  have hm (f : Bool × Bool → Bool) (k : Bool × Bool) (b : Bool) :
      mass e (bitLaw f) k b • (e.states k).M = if f k = b then J k.1 k.2 else 0 := by
    change ((J k.1 k.2).trace * (ProbDistribution.constant (f k) b : ℝ)) •
      (blockState (J k.1 k.2) (hj _ _)).M = _
    rw [ProbDistribution.constant_def']
    split <;> simp [blockState_spec]
  refine ⟨e, bitLaw Prod.fst, bitLaw Prod.snd, ?_, ?_⟩
  · funext i
    simp only [response, hm, Fintype.sum_prod_type, Fintype.sum_bool]
    cases i <;> simp [hr]
  · funext j
    simp only [response, hm, Fintype.sum_prod_type, Fintype.sum_bool]
    cases j <;> simp [hc]

end Steering
