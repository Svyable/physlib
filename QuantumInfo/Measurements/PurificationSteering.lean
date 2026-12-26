/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringLift
public import QuantumInfo.Measurements.SteeringEnsemble

/-!
# Steering from arbitrary finite purifications

A purification realizes exactly the ensembles averaging to its receiver marginal.

## i. Overview

The sender acts on the first register of a pure state. The receiver's state for
each outcome is computed from the joint amplitudes and the corresponding effect.
Lifting a positive decomposition of the marginal supplies a measurement realizing
every requested block, with no invertibility or equal-dimension assumption.

## ii. Key results

- `Steering.blocks_iff` characterizes remote blocks for a fixed purification.
- `Steering.ensemble_iff` characterizes achievable mixed-state ensembles.
- `Steering.success_iff` gives the exact constraint for a single success flag.
- `Steering.conditional_iff` gives the normalized form for positive probability.
- `Steering.canonical_ensemble_iff` applies the result to Physlib's purification.

## iii. Table of contents

- A. Computing remote blocks
- B. Reconstructing an ensemble
- C. Heralded preparation
- D. Canonical purification

## iv. References

* None.

-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexOrder

namespace Steering

variable {A D X : Type*} [Fintype A] [Fintype D] [Fintype X]
  [DecidableEq A] [DecidableEq D] [DecidableEq X]

/-! ## A. Computing remote blocks -/

/-- Each column records the receiver amplitudes for a fixed sender basis element. -/
def amplitudes (ψ : Ket (A × D)) : Matrix D A ℂ :=
  Matrix.of fun i a => ψ (a, i)

/-- A purification factors its marginal through the amplitude matrix. -/
lemma marginal (ψ : Ket (A × D)) :
    (MState.pure ψ).traceLeft.m = amplitudes ψ * (amplitudes ψ)ᴴ := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  rfl

/-- State of the sender's output register and the untouched receiver. -/
def joint (ψ : Ket (A × D)) (L : CPTPMap A X) : MState (X × D) :=
  (L ⊗ᶜᵖ CPTPMap.id (dIn := D)) (MState.pure ψ)

/-- Summing over the output basis leaves the receiver's marginal unchanged. -/
lemma total (ψ : Ket (A × D)) (L : CPTPMap A X) :
    ∑ x, (joint ψ L).rightBlock x = (MState.pure ψ).traceLeft.M := by
  rw [joint, CPTPMap.sum_rightBlock_prod, CPTPMap.id_MState]

/-- Entry of the sender channel on a matrix unit, using the transposed measurement. -/
lemma flag_entry (F : POVM X A) (x : X) (a b : A) :
    F.steeringMap.map (Matrix.single a b 1) x x = (F.mats x).mat a b := by
  change F.steeringMap.choi (x, a) (x, b) = _
  rw [POVM.steeringMap, CPTPMap.choi_of_CPTP_of_choi, F.flagChoi_apply]

/-- A flag selects a positive block obtained by sandwiching its effect. -/
lemma block_formula (ψ : Ket (A × D)) (F : POVM X A) (x : X) :
    ((joint ψ F.steeringMap).rightBlock x).mat =
      amplitudes ψ * (F.mats x).mat * (amplitudes ψ)ᴴ := by
  apply Matrix.ext
  intro i j
  change (F.steeringMap.map.kron (LinearMap.id : MatrixMap D D ℂ))
    (MState.pure ψ).m (x, i) (x, j) = _
  rw [MatrixMap.kron_def, Matrix.mul_assoc]
  simp only [LinearMap.id_apply, flag_entry, MState.pure_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.mul_sum, amplitudes, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp [Matrix.single_apply, ite_and, mul_ite, ite_mul, mul_left_comm]

/-! ## B. Reconstructing an ensemble -/

/-- A positive matrix regarded as a Hermitian effect before normalization. -/
def asEffect (M : Matrix A A ℂ) (hm : M.PosSemidef) : HermitianMat A ℂ :=
  ⟨M, hm.1⟩

/-- Bundle positive matrices summing to the identity as a sender measurement. -/
def effects (F : X → Matrix A A ℂ) (hf : ∀ x, (F x).PosSemidef) (hs : ∑ x, F x = 1) :
    POVM X A where
  mats x := asEffect (F x) (hf x)
  nonneg x := HermitianMat.zero_le_iff.mpr (hf x)
  normalized := HermitianMat.ext
    ((HermitianMat.mat_finset_sum (fun x => asEffect (F x) (hf x)) Finset.univ).trans hs)

variable [Nonempty X]

/-- Every positive decomposition of the marginal can be realized by a single measurement. -/
lemma measurement_of_blocks (ψ : Ket (A × D)) (B : X → HermitianMat D ℂ)
    (hb : ∀ x, 0 ≤ B x) (ht : ∑ x, B x = (MState.pure ψ).traceLeft.M) :
    ∃ F : POVM X A, ∀ x, (joint ψ F.steeringMap).rightBlock x = B x := by
  have hs : ∑ x, (B x).mat = amplitudes ψ * (amplitudes ψ)ᴴ := by
    rw [← HermitianMat.mat_finset_sum, ht, MState.mat_M, marginal]
  obtain ⟨F, hf, hn, he⟩ := lift_decomposition (amplitudes ψ) (fun x => (B x).mat)
    (fun x => HermitianMat.zero_le_iff.mp (hb x)) hs
  refine ⟨effects F hf hn, fun x => HermitianMat.ext ?_⟩
  rw [block_formula]
  exact he x

/-- Exact reachability of a family of subnormalized states by a local channel. -/
lemma blocks_iff (ψ : Ket (A × D)) (B : X → HermitianMat D ℂ) :
    (∃ L : CPTPMap A X, ∀ x, (joint ψ L).rightBlock x = B x) ↔
      (∀ x, 0 ≤ B x) ∧ ∑ x, B x = (MState.pure ψ).traceLeft.M := by
  constructor
  · rintro ⟨L, h⟩
    have he : (joint ψ L).rightBlock = B := _root_.funext h
    rw [← he]
    exact ⟨(joint ψ L).rightBlock_nonneg, total ψ L⟩
  · rintro ⟨hb, ht⟩
    obtain ⟨F, h⟩ := measurement_of_blocks ψ B hb ht
    exact ⟨F.steeringMap, h⟩

/-- An ensemble is achievable precisely when its weighted average is the marginal.
Zero-weight outcomes are represented by zero blocks. -/
lemma ensemble_iff (ψ : Ket (A × D)) (e : MEnsemble D X) :
    (∃ L : CPTPMap A X, ∀ x, (joint ψ L).rightBlock x = (e.distr x : ℝ) • (e.states x).M) ↔
      Ensemble.mix e = (MState.pure ψ).traceLeft := by
  have hm : ∑ x, (e.distr x : ℝ) • (e.states x).M = (Ensemble.mix e).M := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_finset_sum]
    exact (Ensemble.mix_of e).symm
  rw [blocks_iff, hm, and_iff_right
    (show ∀ x, 0 ≤ (e.distr x : ℝ) • (e.states x).M from
      fun x => smul_nonneg Prob.zero_le_coe (e.states x).nonneg)]
  exact ⟨MState.ext, congrArg MState.M⟩

/-! ## C. Heralded preparation -/

/-- A single success block is feasible precisely when it fits below the marginal. -/
lemma success_iff (ψ : Ket (A × D)) (σ : MState D) {p : ℝ} (hp : 0 ≤ p) :
    (∃ L : CPTPMap A Bool, (joint ψ L).rightBlock true = p • σ.M) ↔
      p • σ.M ≤ (MState.pure ψ).traceLeft.M := by
  constructor
  · rintro ⟨L, h⟩
    rw [← h, ← total ψ L]
    exact Finset.single_le_sum (fun x _ => (joint ψ L).rightBlock_nonneg x) (Finset.mem_univ true)
  · intro h
    let B : Bool → HermitianMat D ℂ := fun b =>
      if b then p • σ.M else (MState.pure ψ).traceLeft.M - p • σ.M
    have hb : ∀ b, 0 ≤ B b := by
      intro b
      cases b
      · exact sub_nonneg.mpr h
      · exact smul_nonneg hp σ.nonneg
    obtain ⟨L, hl⟩ := (blocks_iff ψ B).mpr ⟨hb, by simp [B]⟩
    exact ⟨L, hl true⟩

/-- For positive probability, the same condition characterizes the normalized state. -/
lemma conditional_iff (ψ : Ket (A × D)) (σ : MState D) {p : ℝ} (hp : 0 < p) :
    (∃ L : CPTPMap A Bool, (joint ψ L).outcomeWeight true = p ∧
      ∃ h : 0 < (joint ψ L).outcomeWeight true, (joint ψ L).conditionalRight true h = σ) ↔
      p • σ.M ≤ (MState.pure ψ).traceLeft.M := by
  rw [← success_iff ψ σ hp.le]
  constructor
  · rintro ⟨L, rfl, h, rfl⟩
    exact ⟨L, ((joint ψ L).outcomeWeight_smul_conditionalRight true h).symm⟩
  · rintro ⟨L, hl⟩
    have hw := (joint ψ L).outcomeWeight_of_rightBlock true hl
    have h : 0 < (joint ψ L).outcomeWeight true := hw.symm ▸ hp
    exact ⟨L, hw, h, (joint ψ L).conditionalRight_eq true hl h⟩

/-! ## D. Canonical purification -/

/-- Put the purifying register of the library's canonical purification first. -/
def canonical (ρ : MState D) : Ket (D × D) :=
  ρ.purify.relabel (Equiv.prodComm D D).symm

lemma canonical_marginal (ρ : MState D) : (MState.pure (canonical ρ)).traceLeft = ρ := by
  change (MState.pure ρ.purify).SWAP.traceLeft = ρ
  rw [MState.traceLeft_SWAP, MState.purify_spec]

/-- Every decomposition of any density matrix is realized on its canonical purification. -/
lemma canonical_ensemble_iff (ρ : MState D) (e : MEnsemble D X) :
    (∃ L : CPTPMap D X, ∀ x, (joint (canonical ρ) L).rightBlock x =
      (e.distr x : ℝ) • (e.states x).M) ↔ Ensemble.mix e = ρ := by
  rw [ensemble_iff, canonical_marginal]

end Steering
