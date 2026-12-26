/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringFive

/-!
# Strict ordering of three noise thresholds

The minimum for a single fixed triple descends through seven, six, five and four labels.

## i. Overview

Compare each budget with its predecessor. The passing set for each budget
is a closed upper interval of noise fractions. Concrete models and separation
certificates put the three endpoints in disjoint rational intervals.
All four regimes have positive length. Full noise is excluded from the last
regime because every report then coincides.

## ii. Key results

- `Steering.transition_boxes` separates the three critical fractions.
- `Steering.label_staircase` identifies the exact minimum at every nonterminal noise level.
- `Steering.grid_infimum` eliminates the continuous optimization for the last threshold.

## iii. Table of contents

- A. Comparing consecutive budgets
- B. Strict separation
- C. Finite formula for the last threshold

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

variable {η : ℝ}

/-! ## A. Comparing consecutive budgets -/

/-- Critical noise fraction for a given positive budget in the oblique example. -/
def noiseCut (P : Triad) (n : ℕ) : ℝ :=
  1 - criticalVisibility n (testA P) (testB P) (testC P)

/-- Exact minimum along the white-noise ray. -/
def AtCount (P : Triad) (η : ℝ) (n : ℕ) : Prop :=
  IsLeast (labelSizes ((1-η) • testA P) ((1-η) • testB P) ((1-η) • testC P)) n

lemma consecutive_cuts (P : Triad) {n : ℕ} (hn : 0 < n) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    AtCount P η (n+1) ↔ noiseCut P (n+1) ≤ η ∧ η < noiseCut P n := by
  have ht : 1-η ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hη.2, sub_le_self _ hη.1⟩
  rw [AtCount, minimum_iff, Nat.add_sub_cancel, label_visibility_iff (Nat.succ_pos n) ht,
    label_visibility_iff hn ht, not_le, noiseCut, noiseCut]
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

/-! ## B. Strict separation -/

lemma transition_boxes (P : Triad) :
    noiseCut P 6 ∈ Set.Ioc (6/1000 : ℝ) (14/1000) ∧
    noiseCut P 5 ∈ Set.Ioc (16/1000 : ℝ) (62/1000) ∧
    noiseCut P 4 ∈ Set.Ioc (70/1000 : ℝ) (1373/12500) := by
  have h7 := (seven_window (test_seven P)
    (by constructor <;> norm_num : (994/1000 : ℝ) ∈ Set.Icc 0 1)).mp
    (seven_persists P (by constructor <;> norm_num))
  have h6 (v : ℝ) (hv : v ∈ Set.Icc (984/1000 : ℝ) (986/1000)) :
      noiseCut P 6 ≤ 1-v ∧ 1-v < noiseCut P 5 := by
    apply (consecutive_cuts P (by decide : 0 < 5)
      (by constructor <;> linarith [hv.1, hv.2] : 1-v ∈ Set.Icc (0 : ℝ) 1)).mp
    rw [AtCount, sub_sub_cancel]
    exact six_interval P hv
  have h5 := five_endpoint P
  have hm := (label_visibility_iff (by decide : 0 < 5)
    (by constructor <;> norm_num : (469/500 : ℝ) ∈ Set.Icc 0 1)).mp (fitsLabels_iff.mpr h5)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, four_bracket P⟩
  · unfold noiseCut
    linarith
  · linarith [(h6 (986/1000) (by constructor <;> norm_num)).1]
  · linarith [(h6 (984/1000) (by constructor <;> norm_num)).2]
  · unfold noiseCut
    linarith

/-- Each critical point belongs to the regime with the smaller label count. -/
lemma label_staircase (P : Triad) (hη : η ∈ Set.Ico (0 : ℝ) 1) :
    (AtCount P η 7 ↔ η < noiseCut P 6) ∧
    (AtCount P η 6 ↔ noiseCut P 6 ≤ η ∧ η < noiseCut P 5) ∧
    (AtCount P η 5 ↔ noiseCut P 5 ≤ η ∧ η < noiseCut P 4) ∧
    (AtCount P η 4 ↔ noiseCut P 4 ≤ η) := by
  have ht : 1-η ∈ Set.Icc (0 : ℝ) 1 := ⟨(sub_pos.mpr hη.2).le, sub_le_self _ hη.1⟩
  refine ⟨?_, consecutive_cuts P (by decide : 0 < 5) ⟨hη.1, hη.2.le⟩,
    consecutive_cuts P (by decide : 0 < 4) ⟨hη.1, hη.2.le⟩, exact_oblique_transition P hη⟩
  rw [AtCount, seven_window (test_seven P) ht, noiseCut]
  constructor <;> intro h <;> linarith

/-! ## C. Finite formula for the last threshold -/

/-- The sharp four-label transition equals the infimum of the finite mesh bounds. -/
lemma grid_infimum (P : Triad) :
    IsGLB {u : ℝ | ∃ n : ℕ, 0 < n ∧ u = 1 - gridBest n (testA P) (testB P) (testC P)}
      (noiseCut P 4) := by
  change IsGLB _ (collapseNoise (testA P) (testB P) (testC P))
  constructor
  · rintro _ ⟨n, hn, rfl⟩
    exact (noise_grid_interval P hn).2
  · intro b hb
    by_contra! h
    let θ := collapseNoise (testA P) (testB P) (testC P)
    have he : 0 < b - θ := sub_pos.mpr h
    obtain ⟨n, hn⟩ := exists_nat_gt (Real.sqrt 54 / (b - θ))
    have hn' : (0 : ℝ) < n := lt_trans (by positivity) hn
    have hx := hb (show 1 - gridBest n (testA P) (testB P) (testC P) ∈
        {u : ℝ | ∃ m : ℕ, 0 < m ∧ u = 1 - gridBest m (testA P) (testB P) (testC P)} from
      ⟨n, by exact_mod_cast hn', rfl⟩)
    have hu := (transition_precision P he hn).2
    change 1 - gridBest n (testA P) (testB P) (testC P) < θ + (b - θ) at hu
    linarith only [hu, hx]

end Steering
