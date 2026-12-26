/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Entropy.DPI

/-!
# Holevo information under quantum channels

Finite ensemble data processing and the prior entropy bound.

## i. Overview

The support of the mean contains every positive-weight signal. This lets
us sum real relative entropies without imposing full rank or assigning
a finite value to an infinite divergence on a null event.

## ii. Key results

- `channel_le` contracts the entropy gap under a quantum channel.
- `recovered_gap` gives equality under a common recovery channel.
- `prior_le_bound` bounds the gap by the label entropy.

## iii. Table of contents

- A. Finite ensembles
- B. Relative entropy and data processing
- C. Prior information

## iv. References

The relative entropy inequalities in `QuantumInfo.Entropy.DPI` and
`QuantumInfo.Entropy.Relative`.
-/

@[expose] public section

noncomputable section

namespace GuessTrial.OpenSpin.Holevo

open scoped RealInnerProductSpace HermitianMat

/-! ## A. Finite ensembles -/

variable {M D Y : Type*} [Fintype M] [Fintype D] [DecidableEq D]
    [Fintype Y] [DecidableEq Y]

/-- Mean density operator of a finite message ensemble. -/
def average (μ : ProbDistribution M) (x : M → MState D) : MState D where
  M := ∑ i, (μ i : ℝ) • (x i).M
  nonneg := Finset.sum_nonneg fun i _ ↦ smul_nonneg (μ i).2.1 (x i).nonneg
  tr := by
    rw [HermitianMat.trace_sum]
    simp only [HermitianMat.trace_smul, MState.tr, mul_one, μ.normalized]

/-- Von Neumann entropy gap of the ensemble, in nats. -/
def quantumGap (μ : ProbDistribution M) (x : M → MState D) : ℝ :=
  Sᵥₙ (average μ x) - ∑ i, (μ i : ℝ) * Sᵥₙ (x i)

lemma support_average (μ : ProbDistribution M) (x : M → MState D) (i : M)
    (hi : (μ i : ℝ) ≠ 0) : (average μ x).M.ker ≤ (x i).M.ker := by
  change (∑ j, (μ j : ℝ) • (x j).M).ker ≤ _
  rw [HermitianMat.ker_sum _ (fun j ↦ smul_nonneg (μ j).2.1 (x j).nonneg)]
  exact (iInf_le _ i).trans_eq (HermitianMat.ker_pos_smul _ hi)

lemma average_channel (μ : ProbDistribution M) (x : M → MState D) (Φ : CPTPMap D Y) :
    Φ (average μ x) = average μ (fun i ↦ Φ (x i)) := by
  apply MState.ext
  apply HermitianMat.ext
  change Φ.map (∑ i, (μ i : ℝ) • (x i).M).mat = (∑ i, (μ i : ℝ) • (Φ (x i)).M).mat
  rw [HermitianMat.mat_finset_sum, HermitianMat.mat_finset_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [HermitianMat.mat_smul, HermitianMat.mat_smul, LinearMap.map_smul_of_tower]
  rfl

/-! ## B. Relative entropy and data processing -/

/-- Real-valued relative entropy on the support of the ensemble mean. -/
lemma relative_term (ρ σ : MState D) (h : σ.M.ker ≤ ρ.M.ker) :
    (qRelativeEnt ρ σ).toEReal = ((-Sᵥₙ ρ - ⟪ρ.M, σ.M.log⟫ : ℝ) : EReal) := by
  rw [qRelativeEnt_ker h, inner_sub_right, Sᵥₙ_eq_neg_trace_log, neg_neg,
    real_inner_comm ρ.M.log]

lemma relative_sum (μ : ProbDistribution M) (x : M → MState D) :
    ∑ i, (μ i : ℝ) * (-Sᵥₙ (x i) - ⟪(x i).M, (average μ x).M.log⟫) = quantumGap μ x := by
  have he : ∑ i, (μ i : ℝ) * ⟪(x i).M, (average μ x).M.log⟫ = -Sᵥₙ (average μ x) := by
    rw [Sᵥₙ_eq_neg_trace_log, neg_neg, real_inner_comm]
    change _ = ⟪∑ i, (μ i : ℝ) • (x i).M, (average μ x).M.log⟫
    simp only [sum_inner, real_inner_smul_left]
  simp only [mul_sub, Finset.sum_sub_distrib, he, mul_neg, Finset.sum_neg_distrib, quantumGap]
  ring

/-- Every quantum channel contracts the information of a finite ensemble.
Messages of zero prior mass require no support inclusion. -/
lemma channel_le (μ : ProbDistribution M) (x : M → MState D) (Φ : CPTPMap D Y) :
    quantumGap μ (fun i ↦ Φ (x i)) ≤ quantumGap μ x := by
  rw [← relative_sum, ← relative_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : (μ i : ℝ) = 0
  · rw [hi, zero_mul, zero_mul]
  apply mul_le_mul_of_nonneg_left _ (μ i).2.1
  have hd : qRelativeEnt (Φ (x i)) (Φ (average μ x)) ≤ qRelativeEnt (x i) (average μ x) :=
    sandwichedRenyiEntropy_DPI_eq_one _ _ _
  rw [average_channel] at hd
  have h := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hd
  rw [relative_term _ _ (support_average μ (fun j ↦ Φ (x j)) i hi),
    relative_term _ _ (support_average μ x i hi), EReal.coe_le_coe_iff] at h
  exact h

/-- Exact recovery on the signal states suffices for equality. -/
lemma recovered_gap (μ : ProbDistribution M) (x : M → MState D)
    (Φ : CPTPMap D Y) (Ψ : CPTPMap Y D) (hr : ∀ i, Ψ (Φ (x i)) = x i) :
    quantumGap μ (fun i ↦ Φ (x i)) = quantumGap μ x := by
  refine (channel_le μ x Φ).antisymm ?_
  simpa only [hr] using channel_le μ (fun i ↦ Φ (x i)) Ψ

/-! ## C. Prior information -/

/-- A quantum memory cannot reveal more than the Shannon entropy of its label. -/
lemma prior_le_bound (μ : ProbDistribution M) (x : M → MState D) :
    quantumGap μ x ≤ Hₛ μ := by
  rw [← relative_sum, Hₛ]
  apply Finset.sum_le_sum
  intro i hi
  change _ ≤ Real.negMulLog (μ i)
  by_cases hz : (μ i : ℝ) = 0
  · simp [hz]
  have hp := (μ i).2.1
  have hs : (μ i : ℝ) • (x i).M ≤ (average μ x).M :=
    Finset.single_le_sum (f := fun j ↦ (μ j : ℝ) • (x j).M)
      (fun j _ ↦ smul_nonneg (μ j).2.1 (x j).nonneg) hi
  have hd : (x i).M ≤ (μ i : ℝ)⁻¹ • (average μ x).M := by
    simpa only [inv_smul_smul₀ hz] using smul_le_smul_of_nonneg_left hs (inv_nonneg.mpr hp)
  have h := EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    (qRelativeEnt_op_le (ρ := x i) (σ := average μ x) hd)
  have hl := Real.log_nonpos hp (μ i).2.2
  rw [relative_term _ _ (support_average μ x i hz), EReal.coe_ennreal_ofReal,
    Real.log_inv, max_eq_left (neg_nonneg.mpr hl), EReal.coe_le_coe_iff] at h
  simpa only [Real.negMulLog_def, mul_neg, neg_mul] using mul_le_mul_of_nonneg_left h hp

end GuessTrial.OpenSpin.Holevo

end
