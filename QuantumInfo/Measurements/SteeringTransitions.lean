/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringSix
public import QuantumInfo.Measurements.SteeringFourExclusion

/-!
# Successive label thresholds for one fixed geometry

A single white-noise ray has open seven-label and six-label intervals before four labels suffice.

## i. Overview

The original visibility-one triple is held fixed. The integer certificates give
lower bounds on support. An antipodal construction supplies six labels, and
the asymmetric tetrahedron supplies four. Finite meshes refine the enclosure
of the four-label threshold with a controlled loss.

## ii. Key results

- `Steering.seven_persists` and `Steering.interior_example` give the seven-label region.
- `Steering.four_bracket` separates the transition to four from the six-label interval.
- `Steering.transition_precision` gives a mesh resolution for any positive tolerance.

## iii. Table of contents

- A. Seven labels
- B. Four labels
- C. Arbitrary precision

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

variable {v : ℝ}

/-! ## A. Seven labels -/

lemma seven_persists (P : Triad) (hv : v ∈ Set.Icc (994/1000 : ℝ) 1) :
    IsLeast (labelSizes (v • testA P) (v • testB P) (v • testC P)) 7 := by
  have ht : v ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hv.1], hv.2⟩
  have hu : 1 ≤ criticalVisibility 7 (testA P) (testB P) (testC P) := by
    apply (label_visibility_iff (by decide : 0 < 7) (Set.right_mem_Icc.mpr zero_le_one)).mp
    simpa only [one_smul] using fitsLabels_iff.mpr (test_seven P).1
  refine ⟨fitsLabels_iff.mp ((label_visibility_iff (by decide : 0 < 7) ht).mpr
    (ht.2.trans hu)), ?_⟩
  rintro n ⟨I, inst, rfl, hm⟩
  obtain ⟨F, hf, hw⟩ := pattern_bound P hm
  exact (diagonal_required hw hv.1).trans hf

lemma interior_example (P : Triad) :
    attenuated (A := testA P) (B := testB P) (C := testC P) (axis_trace _ _ _ _)
      (axis_trace _ _ _ _) (axis_trace _ _ _ _) (994/1000) ∈ interior sevenRegion := by
  have ht : (994/1000 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  exact seven_interior _ _ _ (test_seven P) ht ((seven_window (test_seven P)
    ⟨ht.1.le, ht.2.le⟩).mp (seven_persists P ⟨le_rfl, ht.2.le⟩))

/-! ## B. Four labels -/

lemma four_bracket (P : Triad) :
    collapseNoise (testA P) (testB P) (testC P) ∈ Set.Ioc (43/1000 : ℝ) (1373/12500) := by
  refine ⟨?_, ?_⟩
  · by_contra! h
    have hf := (collapse_iff (by constructor <;> norm_num :
      (43/1000 : ℝ) ∈ Set.Icc 0 1)).mpr h
    obtain ⟨I, inst, hi, hm⟩ := fitsLabels_iff.mp hf
    obtain ⟨F, hc, hw⟩ := pattern_bound P hm
    have hl := (four_excluded hw (by norm_num)).trans hc
    omega
  · apply (collapse_iff (by constructor <;> norm_num : (1373/12500 : ℝ) ∈ Set.Icc 0 1)).mp
    rw [show 1 - (1373/12500 : ℝ) = 11127/12500 by norm_num]
    exact refined_fit P

lemma exact_oblique_transition (P : Triad) (hv : v ∈ Set.Ico (0 : ℝ) 1) :
    IsLeast (labelSizes ((1-v) • testA P) ((1-v) • testB P) ((1-v) • testC P)) 4 ↔
      collapseNoise (testA P) (testB P) (testC P) ≤ v :=
  exact_four_noise (perturbed_independent P
    (by constructor <;> norm_num : FullDirection (2/3) (2/3) (1/3))
    (by norm_num : (0 : ℝ) < 1/4) (by norm_num)) hv

/-! ## C. Arbitrary precision -/

/-- The finite upper estimates converge with an explicit resolution requirement. -/
lemma transition_precision (P : Triad) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : Real.sqrt 54 / ε < (n : ℝ)) :
    let θ := collapseNoise (testA P) (testB P) (testC P)
    let u := 1 - gridBest n (testA P) (testB P) (testC P)
    θ ≤ u ∧ u < θ + ε := by
  have hn' : (0 : ℝ) < n := lt_trans (by positivity) hn
  obtain ⟨hl, hu⟩ := noise_grid_interval P (by exact_mod_cast hn' : 0 < n)
  have he : Real.sqrt 54 / n < ε := by
    rw [div_lt_iff₀ hn', mul_comm]
    exact (div_lt_iff₀ hε).mp hn
  dsimp only
  exact ⟨hu, by linarith⟩

end Steering
