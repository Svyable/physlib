/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Entropy.DPI
public import QuantumInfo.Measurements.POVM

/-!
# The finite Holevo bound

Data processing and measurement bounds for a finite ensemble of mixed states.

## i. Overview

Express the entropy gap as the weighted relative entropy from each
signal to the average state. The support argument only needs positive
prior weights, so zero probabilities and singular states are allowed.
Measurement followed by discarding the system yields a classical state.
Its entropy gap gives the Shannon information of the measurement.

## ii. Key results

- `channel_le` proves data processing for the Holevo quantity.
- `chi_le_entropy` bounds it by the entropy of the label.
- `measurement_le` proves the Holevo bound for a finite POVM.
- `measurement_eq_of_recovery` gives a sufficient condition for equality.

## iii. Table of contents

- A. Finite ensembles
- B. Relative entropy and data processing
- C. Prior information
- D. Information from a measurement

## iv. References

Relative entropy data processing in `QuantumInfo.Entropy.DPI` and the
measurement channel in `QuantumInfo.Measurements.POVM`.
-/

@[expose] public section
noncomputable section

namespace Holevo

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
def chi (μ : ProbDistribution M) (x : M → MState D) : ℝ :=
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
    ∑ i, (μ i : ℝ) * (-Sᵥₙ (x i) - ⟪(x i).M, (average μ x).M.log⟫) = chi μ x := by
  have he : ∑ i, (μ i : ℝ) * ⟪(x i).M, (average μ x).M.log⟫ = -Sᵥₙ (average μ x) := by
    rw [Sᵥₙ_eq_neg_trace_log, neg_neg, real_inner_comm]
    change _ = ⟪∑ i, (μ i : ℝ) • (x i).M, (average μ x).M.log⟫
    simp only [sum_inner, real_inner_smul_left]
  simp only [mul_sub, Finset.sum_sub_distrib, he, mul_neg, Finset.sum_neg_distrib, chi]
  ring

/-- Every quantum channel contracts the information of a finite ensemble.
Messages of zero prior mass require no support inclusion. -/
lemma channel_le (μ : ProbDistribution M) (x : M → MState D) (Φ : CPTPMap D Y) :
    chi μ (fun i ↦ Φ (x i)) ≤ chi μ x := by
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
    chi μ (fun i ↦ Φ (x i)) = chi μ x := by
  refine (channel_le μ x Φ).antisymm ?_
  simpa only [hr] using channel_le μ (fun i ↦ Φ (x i)) Ψ

/-! ## C. Prior information -/

/-- A quantum memory cannot reveal more than the Shannon entropy of its label. -/
lemma chi_le_entropy (μ : ProbDistribution M) (x : M → MState D) :
    chi μ x ≤ Hₛ μ := by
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
/-! ## D. Information from a measurement -/

open Matrix Real

/-- Classical encoding preserves the Shannon entropy of the distribution. -/
lemma classical_entropy (p : ProbDistribution D) : Sᵥₙ (MState.ofClassical p) = Hₛ p := by
  let v := fun i ↦ (p i : ℝ)
  have h : (diagonal (fun i ↦ (v i : ℂ))).PosSemidef := (MState.ofClassical p).psd
  have he : (diagonal (fun i ↦ (v i : ℂ))).charpoly.roots =
      Finset.univ.val.map (fun i ↦ (v i : ℂ)) := by
    rw [charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [h.1.roots_charpoly_eq_eigenvalues] at he
  have hm := congrArg (fun s : Multiset ℂ ↦ (s.map (fun z ↦ negMulLog z.re)).sum) he
  simp only [Multiset.map_map] at hm
  exact hm

omit [DecidableEq Y] in
/-- The unconditional output law is the mixture of the conditional laws. -/
lemma measure_average (Λ : POVM Y D) (μ : ProbDistribution M) (x : M → MState D) (y : Y) :
    (Λ.measure (average μ x) y : ℝ) = ∑ i, (μ i : ℝ) * (Λ.measure (x i) y : ℝ) := by
  change ⟪Λ.mats y, ∑ i, (μ i : ℝ) • (x i).M⟫ =
    ∑ i, (μ i : ℝ) * ⟪Λ.mats y, (x i).M⟫
  simp only [inner_sum, real_inner_smul_right]

/-- Shannon information of the measurement output about the label, in nats. -/
def information (Λ : POVM Y D) (μ : ProbDistribution M) (x : M → MState D) : ℝ :=
  Hₛ (Λ.measure (average μ x)) - ∑ i, (μ i : ℝ) * Hₛ (Λ.measure (x i))

lemma information_eq_chi (Λ : POVM Y D) (μ : ProbDistribution M) (x : M → MState D) :
    information Λ μ x = chi μ (fun i ↦ Λ.measureDiscard (x i)) := by
  rw [chi, ← average_channel]
  simp only [POVM.measureDiscard_apply, classical_entropy, information]

/-- The Holevo bound for a finite ensemble and an arbitrary finite POVM. -/
lemma measurement_le (Λ : POVM Y D) (μ : ProbDistribution M) (x : M → MState D) :
    information Λ μ x ≤ chi μ x := by
  rw [information_eq_chi]
  exact channel_le _ _ _

/-- A common recovery channel for all signals after measurement implies
that the measurement extracts the full Holevo information. -/
lemma measurement_eq_of_recovery (Λ : POVM Y D) (μ : ProbDistribution M)
    (x : M → MState D) (Ψ : CPTPMap Y D)
    (h : ∀ i, Ψ (MState.ofClassical (Λ.measure (x i))) = x i) :
    information Λ μ x = chi μ x := by
  rw [information_eq_chi]
  exact recovered_gap μ x Λ.measureDiscard Ψ (fun i ↦ by rw [Λ.measureDiscard_apply, h])

end Holevo

end
