/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.Thermodynamics.HeatNetwork.OptimalConsensus

/-!
# Minimum cumulative duration of exact discrete heat consensus

## i. Overview

A nonnegative Euler schedule reaching exact consensus must spend at least
the sum of the reciprocals of its distinct initially active eigenvalues.
The distinct-spectrum enumeration attains this duration simultaneously
with the minimum number of steps. Under the existing diagonal-margin
admissibility criterion the same optimal schedule is admissible.
The duration is a sum of discrete increments, not a finite-time
convergence claim for the continuous heat differential equation.

## ii. Key results

- `activeDuration_le_of_exact`: sharp cumulative duration lower bound.
- `spectralStep_duration`: exact duration of the attaining schedule.
- `optimal_schedule_duration`: simultaneous admissible optima.
- `OptimalConsensusExamples.triangle_duration_bound`: native sharp example.

## iii. Table of contents

- A. Minimum duration and attainment
- B. Sharp triangle duration

## iv. References

The finite-horizon reciprocal characterization and attaining enumeration
are in `Physlib.Thermodynamics.HeatNetwork.OptimalConsensus`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Thermodynamics.HeatNetwork

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (N : HeatNetwork ι)

/-! ## A. Minimum duration and attainment -/

/-- Sum of reciprocals of distinct initially active eigenvalues. -/
def activeDuration (T : ι → ℝ) : ℝ :=
  ∑ lam ∈ N.activeSpectrum T, lam⁻¹

variable [Nonempty ι]

/-- Any nonnegative schedule reaching consensus pays each distinct active
reciprocal at least once. -/
lemma activeDuration_le_of_exact (hconn : N.Connected) (h : ℕ → ℝ)
    (hh : ∀ n, 0 ≤ h n) (T : ℕ → ι → ℝ)
    (ht : ∀ n i, T (n + 1) i = T n i + h n * (N.inflow (T n) i / N.capacity i))
    (m : ℕ) (he : ∀ i, T m i = N.mean (T 0)) :
    N.activeDuration (T 0) ≤ ∑ n ∈ range m, h n := by
  classical
  let S := N.activeSpectrum (T 0)
  have hhit := (N.exact_consensus_at_iff hconn h T ht m).mp he
  choose f hfRange hfHit using fun x : S => hhit x x.property
  have hval (x : S) : h (f x) = (x : ℝ)⁻¹ := by
    have hx := (N.activeSpectrum_pos (T 0) x.property).ne'
    apply mul_left_cancel₀ hx
    rw [hfHit x, mul_inv_cancel₀ hx]
  have hinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    have heq : (x : ℝ)⁻¹ = (y : ℝ)⁻¹ := by rw [← hval x, ← hval y, hxy]
    simpa only [inv_inv] using congrArg (fun z : ℝ => z⁻¹) heq
  have hsub : (univ.image f : Finset ℕ) ⊆ range m := by
    intro n hn
    obtain ⟨x, _, rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (hfRange x)
  calc
    _ = ∑ x : S, (x : ℝ)⁻¹ := by
      unfold activeDuration
      simpa [S] using (Finset.sum_attach (N.activeSpectrum (T 0))
        (fun x : ℝ => x⁻¹)).symm
    _ = ∑ x : S, h (f x) := by simp_rw [hval]
    _ = ∑ n ∈ univ.image f, h n :=
      (sum_image (fun _ _ _ _ heq => hinj heq)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hh n)

omit [Nonempty ι] in
/-- The finite enumeration pays exactly the necessary reciprocals, once each. -/
lemma spectralStep_duration (T : ι → ℝ) :
    (∑ n ∈ range (N.activeSpectrum T).card, N.spectralStep T n) =
      N.activeDuration T := by
  classical
  let S := N.activeSpectrum T
  let e := S.equivFin
  calc
    _ = ∑ k : Fin S.card, N.spectralStep T k := by rw [Fin.sum_univ_eq_sum_range]
    _ = ∑ k : Fin S.card, ((e.symm k : S) : ℝ)⁻¹ := by
      apply sum_congr rfl
      intro k _
      unfold spectralStep
      rw [dite_eq_left k.isLt]
    _ = ∑ x : S, (x : ℝ)⁻¹ :=
      Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
    _ = _ := by
      unfold activeDuration
      simpa [S] using (Finset.sum_attach (N.activeSpectrum T) (fun x : ℝ => x⁻¹))

/-- Under the sharp admissibility condition, a single actual schedule
simultaneously attains the minimum horizon and minimum cumulative duration. -/
lemma optimal_schedule_duration (hconn : N.Connected) (T : ι → ℝ)
    (eta : ℝ) (hη : eta ≤ 1) (ha : N.SpectrumAdmissible T eta) :
    ∃ h : ℕ → ℝ, (∀ n, 0 ≤ h n) ∧
      (∀ n i, h n * N.exitRate i ≤ 1 - eta) ∧
      (∀ n, (N.activeSpectrum T).card ≤ n → h n = 0) ∧
      (∀ i, N.scheduledEuler h T (N.activeSpectrum T).card i = N.mean T) ∧
      (∑ n ∈ range (N.activeSpectrum T).card, h n) = N.activeDuration T :=
  ⟨N.spectralStep T, N.spectralStep_nonneg T, N.spectralStep_margin T eta hη ha,
    fun n hn => N.spectralStep_zero T (n := n) hn, N.scheduledEuler_exact hconn T,
    N.spectralStep_duration T⟩

end

/-! ## B. Sharp triangle duration -/

namespace OptimalConsensusExamples

/-- With both initially active modes, any nonnegative exact triangle
schedule must spend at least 1/6 + 1/8 = 7/24. -/
lemma triangle_duration_bound (T : Fin 3 → ℝ)
    (ha : T 0 ≠ T 2) (hb : T 0 - 2 * T 1 + T 2 ≠ 0)
    (h : ℕ → ℝ) (hh : ∀ n, 0 ≤ h n) (m : ℕ)
    (he : ∀ i, triangle.scheduledEuler h T m i = triangle.mean T) :
    (7 / 24 : ℝ) ≤ ∑ n ∈ range m, h n := by
  have h8 : triangle.weightedPair modeEight T ≠ 0 := by
    rw [mode_eight_pair]
    exact sub_ne_zero.mpr ha
  have h6 : triangle.weightedPair modeSix T ≠ 0 := by rwa [mode_six_pair]
  obtain ⟨n, hn, h₁⟩ := triangle.reciprocal_required_of_exact modeEight 8
    (by norm_num) mode_eight_eigen h (triangle.scheduledEuler h T)
    (triangle.scheduledEuler_update h T) m he h8
  obtain ⟨k, hk, h₂⟩ := triangle.reciprocal_required_of_exact modeSix 6
    (by norm_num) mode_six_eigen h (triangle.scheduledEuler h T)
    (triangle.scheduledEuler_update h T) m he h6
  have hne : n ≠ k := by
    intro hz
    rw [hz] at h₁
    linarith only [h₁, h₂]
  have hsub : ({n, k} : Finset ℕ) ⊆ range m := by
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact mem_range.mpr hn
    · exact mem_range.mpr hk
  have hsum := sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hh j)
  rw [sum_insert (by simpa only [mem_singleton] using hne), sum_singleton] at hsum
  linarith only [hsum, h₁, h₂]

/-- The two-step admissible triangle schedule has exactly the optimal duration. -/
lemma triangle_duration_attained :
    (∑ n ∈ range 2, triangleStep n) = (7 / 24 : ℝ) := by
  norm_num [sum_range_succ, triangleStep]

end OptimalConsensusExamples

end Thermodynamics.HeatNetwork
