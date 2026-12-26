/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.ClassicalMechanics.Kuramoto.CriticalGramTransport
public import Physlib.ClassicalMechanics.Kuramoto.OptimalTariff
public import Mathlib.Tactic.FinCases

/-!
# Exact cancellation premium on the physical critical tree

The physical Gram has norm one but the best absolute-row tariff is four thirds.

## i. Overview

The signed projection's absolute matrix has constant row sum
four thirds. For arbitrary strictly positive weights, the three
scaled inequalities sum to a lower bound of four thirds. The
actual physical Gram reindexing transfers both the lower bound
and the unweighted equality case. The spectral gap in this
certificate is exactly one third.

## ii. Key results

- `criticalGram_weightedRows_lower`: no better absolute-row bound.
- `criticalGram_unweighted_tariff`: attained equality.
- `criticalGram_optimalTariff_eq`: exact infimum.
- `criticalGram_absoluteTariff_premium`: exact excess over signed norm.

## iii. Table of contents

- A. Signed projection row optimum
- B. Physical critical-tree tariff gap

## iv. References

The physical matrix transport is in
`Physlib.ClassicalMechanics.Kuramoto.CriticalGramTransport`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace ClassicalMechanics.KuramotoNetwork

/-!
## A. Signed projection row optimum
-/

private lemma signedProjection_abs_mulVec (v : Fin 3 → ℝ) (i : Fin 3) :
    (entrywiseAbsMatrix signedProjectionControl *ᵥ v) i =
      (v i + ∑ j, v j)/3 := by
  fin_cases i <;>
    norm_num [entrywiseAbsMatrix,signedProjectionControl,Matrix.mulVec,dotProduct,
      Fin.sum_univ_succ] <;> ring

private lemma signedProjection_diag_nonneg (i : Fin 3) :
    0 ≤ signedProjectionControl i i := by norm_num [signedProjectionControl]

/-- Every positive scaled-row upper bound on the signed projection is at least four thirds. -/
lemma signedProjection_weightedRows_lower (v : Fin 3 → ℝ) (hv : ∀ i, 0 < v i)
    (b : ℝ) (hrows : ∀ i, weightedRowTariff signedProjectionControl v i ≤ b) :
    (4/3 : ℝ) ≤ b := by
  have hN (i j : Fin 3) : 0 ≤ entrywiseAbsMatrix signedProjectionControl i j := abs_nonneg _
  have h (i : Fin 3) : (v i + ∑ j, v j)/3 ≤ b * v i := by
    have hi := hrows i
    rw [← weightedRowTariff_entrywiseAbs signedProjectionControl signedProjection_diag_nonneg v i,
      weightedRowTariff_eq_mulVec_div _ v hv hN i,div_le_iff₀ (hv i),
      signedProjection_abs_mulVec] at hi
    exact hi
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  norm_num [Fin.sum_univ_succ] at h0 h1 h2
  have hs : 0 < v 0 + v 1 + v 2 := by linarith [hv 0,hv 1,hv 2]
  have ht : (4/3 : ℝ)*(v 0 + v 1 + v 2) ≤ b*(v 0 + v 1 + v 2) := by
    nlinarith
  exact (mul_le_mul_iff_right₀ hs).mp (by simpa only [mul_comm] using ht)

/-- Uniform weights attain the exact lower bound. -/
lemma signedProjection_unweighted_tariff (i : Fin 3) :
    weightedRowTariff signedProjectionControl (fun _ ↦ 1) i = 4/3 := by
  rw [weightedRowTariff,Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  fin_cases i <;> norm_num [signedProjectionControl,Fin.sum_univ_succ]

/-!
## B. Physical critical-tree tariff gap
-/

/-- Every positive scaled bound on the actual physical critical Gram is at least four thirds. -/
lemma criticalGram_weightedRows_lower (v : criticalNetwork.negativePairs criticalPhases → ℝ)
    (hv : ∀ i, 0 < v i) (b : ℝ)
    (hrows : ∀ i, weightedRowTariff (criticalNetwork.jointGram criticalPhases criticalDetour)
      v i ≤ b) : (4/3 : ℝ) ≤ b := by
  apply signedProjection_weightedRows_lower (fun i ↦ v (criticalChordOf i)) (fun i ↦ hv _) b
  intro i
  rw [← criticalGram_weightedRow v i]
  exact hrows _

/-- The actual physical critical Gram attains that bound with uniform weights. -/
lemma criticalGram_unweighted_tariff (c : criticalNetwork.negativePairs criticalPhases) :
    weightedRowTariff (criticalNetwork.jointGram criticalPhases criticalDetour)
      (fun _ ↦ 1) c = 4/3 := by
  obtain ⟨i,rfl⟩ := criticalChordEquiv.surjective c
  change weightedRowTariff (criticalNetwork.jointGram criticalPhases criticalDetour)
    (fun _ ↦ 1) (criticalChordOf i) = _
  rw [criticalGram_weightedRow]
  exact signedProjection_unweighted_tariff i

/-- Four thirds is the actual optimal positive absolute-row tariff, attained. -/
lemma criticalGram_optimalTariff_eq :
    sInf (positiveRowBounds (criticalNetwork.jointGram criticalPhases criticalDetour)) = 4/3 := by
  classical
  let bounds := positiveRowBounds (criticalNetwork.jointGram criticalPhases criticalDetour)
  have hbound (b : ℝ) (hmem : b ∈ bounds) : (4/3 : ℝ) ≤ b := by
    obtain ⟨_,v,hv,hrows⟩ := hmem
    exact criticalGram_weightedRows_lower v hv b hrows
  have hb : BddBelow bounds := ⟨4/3,hbound⟩
  have ha : (4/3 : ℝ) ∈ bounds := by
    refine ⟨by norm_num,fun _ ↦ 1,fun _ ↦ zero_lt_one,fun c ↦ ?_⟩
    exact (criticalGram_unweighted_tariff c).le
  exact le_antisymm (csInf_le hb ha) (le_csInf ⟨_,ha⟩ hbound)

/-- The entrywise absolute matrix of the actual physical Gram has norm four thirds. -/
lemma criticalGram_abs_norm_eq :
    ‖entrywiseAbsMatrix (criticalNetwork.jointGram criticalPhases criticalDetour)‖ = 4/3 :=
  (criticalNetwork.optimalJointGramTariff_eq_norm_abs criticalPhases criticalDetour).symm.trans
    criticalGram_optimalTariff_eq

/-- The actual signed Gram norm is exactly one. -/
lemma criticalGram_norm_eq_one :
    ‖criticalNetwork.jointGram criticalPhases criticalDetour‖ = 1 := by
  unfold jointGram
  have h := Matrix.l2_opNorm_conjTranspose_mul_self
    (criticalNetwork.jointChordMatrix criticalPhases criticalDetour)ᴴ
  rwa [Matrix.conjTranspose_conjTranspose,Matrix.l2_opNorm_conjTranspose,
    criticalJointChordNorm_eq_one,one_mul] at h

/-- Absolute row certificates pay exactly one third more than the actual signed Gram norm. -/
lemma criticalGram_absoluteTariff_premium :
    ‖entrywiseAbsMatrix (criticalNetwork.jointGram criticalPhases criticalDetour)‖ -
      ‖criticalNetwork.jointGram criticalPhases criticalDetour‖ = 1/3 := by
  rw [criticalGram_abs_norm_eq,criticalGram_norm_eq_one]
  norm_num

end ClassicalMechanics.KuramotoNetwork
