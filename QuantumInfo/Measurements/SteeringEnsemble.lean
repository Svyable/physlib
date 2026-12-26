/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.Steering
public import QuantumInfo.States.Ensemble

/-!
# Ensembles obtainable by steering

The achievable finite ensembles from a maximally entangled pair are exactly those with
maximally mixed average.

## i. Overview

Any local channel followed by reading its output in a fixed basis gives positive
remote blocks with a fixed sum. Conversely, multiplying any such blocks by the
dimension gives a POVM, and its transposed measurement realizes the requested blocks.

For a single success flag, it suffices that its unnormalized target fit below the
fixed marginal in the positive semidefinite order. This gives a sharp probability
bound for every pure target.

## ii. Key results

- `CPTPMap.exists_fromMES_iff` characterizes all finite families of remote blocks.
- `CPTPMap.steerable_ensemble_iff` characterizes mixed-state ensembles.
- `CPTPMap.exists_success_iff` characterizes one heralded branch.
- `CPTPMap.pure_success_iff` gives the sharp success threshold.

## iii. Table of contents

- A. Achievable ensembles
- B. A single success flag

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace CPTPMap

variable {D X : Type*} [Fintype D] [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X]

/-! ## A. Achievable ensembles -/

/-- A sender channel applied to the first half of the standard maximally entangled pair. -/
def fromMES (L : CPTPMap D X) : MState (X × D) :=
  (L ⊗ᶜᵖ CPTPMap.id (dIn := D)) (MState.pure (Ket.MES D))

lemma uniform_matrix :
    (MState.uniform : MState D).M = (Fintype.card D : ℝ)⁻¹ • (1 : HermitianMat D ℂ) := by
  apply HermitianMat.ext
  apply Matrix.ext
  intro i j
  change Matrix.diagonal (fun x : D => ((ProbDistribution.uniform x : ℝ) : ℂ)) i j =
    ((Fintype.card D : ℝ)⁻¹ • (1 : Matrix D D ℂ)) i j
  simp [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, Complex.real_smul,
    one_div]

/-- Reading and discarding the sender's output always leaves the maximally mixed state. -/
lemma sum_fromMES (L : CPTPMap D X) :
    ∑ x, L.fromMES.rightBlock x = (MState.uniform : MState D).M := by
  have h := (MState.uniform : MState D).preparationPOVM.sum_steeredPair_rightBlock
  rw [POVM.steeredPair, MState.sum_rightBlock, CPTPMap.traceLeft_prod_apply] at h
  rw [fromMES, MState.sum_rightBlock, CPTPMap.traceLeft_prod_apply, uniform_matrix]
  exact h

/-- Any positive family with the correct sum can be realized by one sender channel. -/
lemma exists_fromMES_iff (B : X → HermitianMat D ℂ) :
    (∃ L : CPTPMap D X, ∀ x, L.fromMES.rightBlock x = B x) ↔
      (∀ x, 0 ≤ B x) ∧ ∑ x, B x = (MState.uniform : MState D).M := by
  constructor
  · rintro ⟨L, h⟩
    have he : L.fromMES.rightBlock = B := _root_.funext h
    rw [← he]
    exact ⟨L.fromMES.rightBlock_nonneg, L.sum_fromMES⟩
  · rintro ⟨hB, hs⟩
    have hd : (Fintype.card D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    let F : POVM X D := {
      mats := fun x => (Fintype.card D : ℝ) • B x
      nonneg := fun x => smul_nonneg (Nat.cast_nonneg _) (hB x)
      normalized := by rw [← Finset.smul_sum, hs, uniform_matrix, smul_inv_smul₀ hd] }
    refine ⟨F.steeringMap, fun x => ?_⟩
    change F.steeredPair.rightBlock x = B x
    rw [F.steeredPair_rightBlock]
    exact inv_smul_smul₀ hd (B x)

/-- The sender can prepare an ensemble exactly when its average is maximally mixed.
A zero weight specifies a zero block and makes no claim about a normalized state. -/
lemma steerable_ensemble_iff (e : MEnsemble D X) :
    (∃ L : CPTPMap D X, ∀ x, L.fromMES.rightBlock x = (e.distr x : ℝ) • (e.states x).M) ↔
      Ensemble.mix e = MState.uniform := by
  have hm : ∑ x, (e.distr x : ℝ) • (e.states x).M = (Ensemble.mix e).M := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_finset_sum]
    exact (Ensemble.mix_of e).symm
  rw [exists_fromMES_iff, hm, and_iff_right
    (show ∀ x, 0 ≤ (e.distr x : ℝ) • (e.states x).M from
      fun x => smul_nonneg Prob.zero_le_coe (e.states x).nonneg)]
  exact ⟨MState.ext, congrArg MState.M⟩

/-! ## B. A single success flag -/

/-- No sender channel can allocate more than the full marginal to a single outcome. -/
lemma fromMES_block_le (L : CPTPMap D X) (x : X) :
    L.fromMES.rightBlock x ≤ (MState.uniform : MState D).M := by
  rw [← L.sum_fromMES]
  exact Finset.single_le_sum (fun y _ => L.fromMES.rightBlock_nonneg y) (Finset.mem_univ x)

/-- For a requested probability, the residual matrix is the only feasibility constraint. -/
lemma exists_success_iff (σ : MState D) {p : ℝ} (hp : 0 ≤ p) :
    (∃ L : CPTPMap D Bool, L.fromMES.rightBlock true = p • σ.M) ↔
      p • σ.M ≤ (MState.uniform : MState D).M := by
  constructor
  · rintro ⟨L, h⟩
    exact h ▸ L.fromMES_block_le true
  · intro h
    let B : Bool → HermitianMat D ℂ := fun b =>
      if b then p • σ.M else (MState.uniform : MState D).M - p • σ.M
    have hB : ∀ b, 0 ≤ B b := by
      intro b
      cases b
      · exact sub_nonneg.mpr h
      · exact smul_nonneg hp σ.nonneg
    obtain ⟨L, hL⟩ := (exists_fromMES_iff B).mpr ⟨hB, by simp [B]⟩
    exact ⟨L, hL true⟩

/-- For a pure target the reciprocal dimension is the greatest attainable probability
of a single success flag. -/
lemma pure_success_iff (ψ : Ket D) {p : ℝ} (hp : 0 ≤ p) :
    (∃ L : CPTPMap D Bool, L.fromMES.rightBlock true = p • (MState.pure ψ).M) ↔
      p ≤ (Fintype.card D : ℝ)⁻¹ := by
  rw [exists_success_iff _ hp, uniform_matrix]
  constructor
  · intro h
    have hself : (MState.pure ψ).exp_val (MState.pure ψ).M = 1 :=
      (Ensemble.MState.exp_val_pure_eq_one_iff _ ψ).mpr rfl
    have ht := HermitianMat.inner_mono (MState.pure ψ).nonneg h
    rw [HermitianMat.inner_smul_right, HermitianMat.inner_smul_right,
      HermitianMat.inner_one, MState.tr, ← MState.exp_val, hself, mul_one, mul_one] at ht
    exact ht
  · intro h
    exact (smul_le_smul_of_nonneg_right h (MState.pure ψ).nonneg).trans
      (smul_le_smul_of_nonneg_left (MState.pure ψ).le_one (hp.trans h))

end CPTPMap
