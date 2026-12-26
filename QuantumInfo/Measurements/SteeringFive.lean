/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringTransitions
import Mathlib.Tactic.Module

/-!
# Five labels between the six-label and four-label regimes

The minimum is exactly five throughout the visibility interval from 0.93 to 0.938.

## i. Overview

Use five positive qubit blocks with rational Bloch coordinates. Only the third
setting needs stochastic responses. The four-label exclusion applies at the
lower endpoint and the explicit model works at the upper endpoint. Monotonicity
and the separation certificates fill in the whole interval.

## ii. Key results

- `Steering.five_endpoint` realizes the five-label model.
- `Steering.five_interval` proves optimality throughout a closed interval.

## iii. Table of contents

- A. The five blocks
- B. Reconstructing the reports
- C. Minimality

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

/-! ## A. The five blocks -/

/-- A subnormalized block at visibility 469/500. -/
def rationalBlock (P : Triad) (p x y z : ℝ) : HermitianMat Qubit ℂ :=
  (1/2 : ℝ) • (p • (1 : HermitianMat Qubit ℂ) + (469/500 : ℝ) • axisVector P x y z)

/-- A common ensemble with five labels. -/
def fiveBlocks (P : Triad) : Fin 5 → HermitianMat Qubit ℂ :=
  ![rationalBlock P (2141/10000) (-8329/60000) (-8329/60000) (2321/20000),
    rationalBlock P (6769/65000) (25039/390000) (25039/390000) (-24833/390000),
    rationalBlock P (2859/10000) (-11671/60000) (4443/20000) (-4463/60000),
    rationalBlock P (2859/10000) (4443/20000) (-11671/60000) (-4463/60000),
    rationalBlock P (2859/26000) (2443/52000) (2443/52000) (15037/156000)]

lemma rationalBlock_positive (P : Triad) (p x y z : ℝ) (hp : 0 ≤ p)
    (hs : (469/500 : ℝ)^2 * (x^2 + y^2 + z^2) ≤ p^2) : 0 ≤ rationalBlock P p x y z := by
  apply smul_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)
  have he : ((469/500 : ℝ) • axisVector P x y z).trace = 0 := by
    simp [HermitianMat.trace_smul, axis_trace]
  apply (block_radius_iff he).mpr
  refine (sq_le_sq₀ (by unfold radial; positivity) hp).mp ?_
  rw [radial_smul (by norm_num : (0 : ℝ) ≤ 469/500), mul_pow, axis_radial_sq]
  exact hs

lemma five_positive (P : Triad) (i : Fin 5) : 0 ≤ fiveBlocks P i := by
  fin_cases i <;> simp [fiveBlocks] <;> apply rationalBlock_positive <;> norm_num

/-! ## B. Reconstructing the reports -/

lemma five_endpoint (P : Triad) :
    5 ∈ labelSizes ((469/500 : ℝ) • testA P) ((469/500 : ℝ) • testB P)
      ((469/500 : ℝ) • testC P) := by
  refine ⟨Fin 5, inferInstance, by simp, (cover_iff_hidden _ _ _).mp
    ⟨fiveBlocks P, five_positive P, ?_, ?_, ?_, ?_⟩⟩
  · simp [Fin.sum_univ_succ, fiveBlocks, rationalBlock, axisVector, CPTPMap.uniform_matrix,
      Qubit]
    module
  · apply (covered_iff _ _).mpr
    refine ⟨![0, 1, 0, 1, 1], ?_, ?_⟩
    · constructor <;> intro i <;> fin_cases i <;> norm_num
    · simp [Fin.sum_univ_succ, fiveBlocks, rationalBlock, testA, axisVector, noisy, signedCoord]
      module
  · apply (covered_iff _ _).mpr
    refine ⟨![0, 1, 1, 0, 1], ?_, ?_⟩
    · constructor <;> intro i <;> fin_cases i <;> norm_num
    · simp [Fin.sum_univ_succ, fiveBlocks, rationalBlock, testB, axisVector, noisy, signedCoord]
      module
  · apply (covered_iff _ _).mpr
    refine ⟨![1, 0, 4/13, 4/13, 1], ?_, ?_⟩
    · constructor <;> intro i <;> fin_cases i <;> norm_num
    · simp [Fin.sum_univ_succ, fiveBlocks, rationalBlock, testC, axisVector, noisy, signedCoord]
      module

/-! ## C. Minimality -/

lemma five_interval (P : Triad) {v : ℝ} (hv : v ∈ Set.Icc (930/1000 : ℝ) (469/500)) :
    IsLeast (labelSizes (v • testA P) (v • testB P) (v • testC P)) 5 := by
  have ht : v ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> linarith [hv.1, hv.2]
  have he := (label_visibility_iff (by decide : 0 < 5)
    (by constructor <;> norm_num : (469/500 : ℝ) ∈ Set.Icc 0 1)).mp
    (fitsLabels_iff.mpr (five_endpoint P))
  refine ⟨fitsLabels_iff.mp ((label_visibility_iff (by decide : 0 < 5) ht).mpr
    (hv.2.trans he)), ?_⟩
  rintro n ⟨I, inst, rfl, hm⟩
  obtain ⟨F, hf, hw⟩ := pattern_bound P hm
  exact (four_excluded hw hv.1).trans hf

end Steering
