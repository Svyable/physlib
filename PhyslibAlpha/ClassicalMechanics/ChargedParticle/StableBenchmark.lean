/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module


public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.LawsonBenchmark
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Stable export at every product above the benchmark infimum

One strict collector realizes the entire open ray of feasible products in the normalized model.

## i. Overview

For density one write z for the confinement product. Choose a positive clearance
d smaller than both one and 25/2 minus the reciprocal of z. Set the collector
voltage to four minus d and export half of d. These are coordinates in separately
normalized voltage and power units. At temperature one the heater
return exceeds the heat requirement, and at nine it falls short. The whole
interval has a uniform cooling margin.

For cycle duration at most 1/16 the two-state stability theorem gives a unique
equilibrium in this window for that choice of voltage and export. Varying the
temperature eliminates the upper confinement cutoff of a fixed-temperature run.
The result is specific to the synthetic reactivity in `LawsonBenchmark`.

## ii. Key results

- `benchmark_stable_design` specifies a strictly transmitting voltage and positive export.
- `benchmark_stable_ray` proves the exact range of stable products.
- `benchmark_products_ray` also gives the range without a stability requirement.

## iii. Table of contents

- A. Heater and cooling estimates
- B. Stable design
- C. Exact range

## iv. References

* The endpoint argument is from `BurnWindow` and the global obstruction is
  from `LawsonBenchmark`.
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.DirectConverter

open Set

variable {z d dt : ℝ}

/-!

## A. Heater and cooling estimates

-/

/-- The unit-density example at confinement product z. -/
def benchmarkAt (z : ℝ) : Burn := {benchmarkBurn with confinement := z}

lemma benchmark_reactivity_band :
    SlopeBand benchmarkBurn.reactivity 1 9 1 1 := by
  intro x hx y hy
  refine ⟨1, ⟨le_rfl, le_rfl⟩, ?_⟩
  dsimp only [benchmarkBurn]
  rw [min_eq_right hx.1, min_eq_right hy.1, add_sub_add_left_eq_sub, one_mul]

lemma benchmark_direct (hd : 0 < d) (hd' : d < 1) :
    strictPower benchmarkVoltage benchmarkCurrent {4 - d} = 4 - d := by
  rw [strictPower_singleton _ _ (by linarith)]
  simp [power, benchmarkCurrent, benchmarkVoltage, sub_lt_self _ hd]

/-- Cold and hot endpoint returns with export d/2. -/
lemma benchmark_returns (hd : 0 < d) (hd' : d < 1) :
    heaterCycle benchmarkVoltage benchmarkCurrent benchmarkPlant 1 {4 - d} 2 (d / 2) 1 =
      3 / 2 - d ∧
    heaterCycle benchmarkVoltage benchmarkCurrent benchmarkPlant 1 {4 - d} 2 (d / 2) 9 =
      15 / 2 - 3 * d / 2 := by
  rw [heaterCycle_eq, benchmark_direct hd hd']
  norm_num [heaterStep, benchmarkVoltage, benchmarkCurrent, benchmarkPlant, sourceGain,
    margin, demand, saturationDrive]
  constructor <;> rw [max_eq_right (by linarith)] <;> ring

/-- The highest cooling slope occurs at the cold end of the window. -/
lemma benchmark_step (hz : 2 / 25 < z) (hdt : 0 < dt) (hs : dt ≤ 1 / 16) :
    dt / (benchmarkAt z).capacity *
      coolingSlope (benchmarkAt z) (sourceGain benchmarkVoltage benchmarkCurrent) 1 1 ≤ 1 := by
  have hp : 0 < z := by linarith
  have hinv : 1 / z < 25 / 2 := (div_lt_iff₀ hp).mpr (by linarith)
  rw [one_div] at hinv
  norm_num [benchmarkAt, benchmarkBurn, coolingSlope, benchmarkVoltage, benchmarkCurrent,
    sourceGain]
  linarith [mul_lt_mul_of_pos_left hinv hdt]

/-!

## B. Stable design

-/

/-- A strictly positive heater at equilibrium implies the export is fully paid. -/
lemma positive_heater_funded {ι : Type*} [Fintype ι] (U I : ι → ℝ) (A : Plant) (B : Burn)
    (he : 0 < B.efficiency) {k : ℕ} {s : Finset ℝ} {J E T P : ℝ} (hp : 0 < P)
    (h : plasmaCycle B U I A k s J E dt (T, P) = (T, P)) :
    Funded U I A k J T B dt s E P := by
  have hret : B.efficiency * heaterCycle U I A k s J E T = P := congrArg Prod.snd h
  have hpos : 0 < max 0 (generation U I A k J T s - E) :=
    pos_of_mul_pos_right (hret.trans_gt hp) he.le
  exact ⟨le_of_lt (sub_pos.mp ((lt_max_iff.mp hpos).resolve_left (lt_irrefl _))), h⟩

/-- One prescribed collector with clearance d supports export d/2 at some
interior temperature. The resulting fixed point attracts nearby perturbations
in both coordinates and is the only fixed point in this temperature window. -/
lemma benchmark_stable_design (hz : 2 / 25 < z) (hdt : 0 < dt) (hs : dt ≤ 1 / 16)
    (hd : 0 < d) (hd' : d < 1) (hslack : d < 25 / 2 - 1 / z) :
    ∃ T ∈ Ioo (1 : ℝ) 9, ∃ P : ℝ, 0 < P ∧
      CoupledStable (plasmaCycle (benchmarkAt z) benchmarkVoltage benchmarkCurrent
        benchmarkPlant 1 {4 - d} 2 (d / 2) dt) (T, P) ∧
      ∀ x ∈ Icc (1 : ℝ) 9, ∀ Q, plasmaCycle (benchmarkAt z) benchmarkVoltage benchmarkCurrent
        benchmarkPlant 1 {4 - d} 2 (d / 2) dt (x, Q) = (x, Q) → (x, Q) = (T, P) := by
  have hp : 0 < z := by linarith
  have hr : Continuous benchmarkBurn.reactivity :=
    (continuous_const.mul (continuous_id.min continuous_const)).add continuous_id
  have hu : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  obtain ⟨hcold, hhot⟩ := benchmark_returns hd hd'
  have hi := inv_pos.mpr hp
  rw [one_div] at hslack
  apply (burn_window_iff (benchmarkAt z) benchmarkVoltage benchmarkCurrent benchmarkPlant
    1 {4 - d} 2 (d / 2) dt (by norm_num) (by norm_num)
    (by norm_num [benchmarkAt, benchmarkBurn]) hdt (by norm_num [benchmarkAt, benchmarkBurn])
    (by norm_num [benchmarkAt, benchmarkBurn]) (by norm_num [benchmarkAt, benchmarkBurn])
    hr.continuousOn benchmark_reactivity_band
    (by norm_num [benchmarkPlant, sourceGain, benchmarkVoltage, benchmarkCurrent])
    (by rw [benchmark_direct hd hd']; norm_num [benchmarkPlant, margin]; linarith)
    (by rw [hcold]; linarith)
    (by rw [benchmark_direct hd hd']
        norm_num [returnSlope, coolingSlope, benchmarkPlant, benchmarkAt, benchmarkBurn,
          sourceGain, benchmarkVoltage, benchmarkCurrent, margin, saturationDrive, hu]
        linarith)
    (benchmark_step hz hdt hs)).mpr
  rw [hcold, hhot]
  norm_num [benchmarkAt, benchmarkBurn, cooling, sourceGain, benchmarkVoltage,
    benchmarkCurrent, hu]
  constructor <;> linarith

/-!

## C. Exact range

-/

/-- Products realized with stable, funded export, allowing arbitrary positive
temperature, installed count and strict voltage set. -/
def stableBenchmarkProducts (dt : ℝ) : Set ℝ :=
  {z | 0 < z ∧ ∃ T : ℝ, 0 < T ∧ ∃ k, StableExportsAbove benchmarkVoltage benchmarkCurrent
    benchmarkPlant k (benchmarkAt z) 2 T dt 0}

lemma stableBenchmark_subset (dt : ℝ) : stableBenchmarkProducts dt ⊆ benchmarkProducts dt := by
  rintro z ⟨hz, T, ht, k, s, hs, E, P, he, hg, hst⟩
  refine ⟨T, ht, k, hz, s, hs, E, P, he, ?_⟩
  have hb : densityBurn {benchmarkBurn with confinement := z / 1} 1 = benchmarkAt z := by
    simp [densityBurn, benchmarkAt]
  rw [hb]
  exact ⟨hg, hst.1⟩

/-- There are no gaps in the set of stable products above the strict threshold. -/
lemma benchmark_stable_ray (hdt : 0 < dt) (hs : dt ≤ 1 / 16) :
    stableBenchmarkProducts dt = Ioi (2 / 25) := by
  ext z
  constructor
  · exact fun h => benchmark_strict hdt (stableBenchmark_subset dt h)
  · intro hz
    have h : 2 / 25 < z := hz
    have hp : 0 < z := by linarith
    have hi : 1 / z < 25 / 2 := (div_lt_iff₀ hp).mpr (by linarith)
    obtain ⟨d, hd, hd'⟩ := exists_between (lt_min zero_lt_one (sub_pos.mpr hi))
    obtain ⟨T, ht, P, hP, hst, _⟩ :=
      benchmark_stable_design h hdt hs hd (lt_min_iff.mp hd').1 (lt_min_iff.mp hd').2
    have hf := positive_heater_funded benchmarkVoltage benchmarkCurrent benchmarkPlant
      (benchmarkAt z) (by norm_num [benchmarkAt, benchmarkBurn]) hP hst.1
    exact ⟨hp, T, zero_lt_one.trans ht.1, 1, {4 - d}, by simp, d / 2, P,
      half_pos hd, hf.1, hst⟩

/-- Equilibrium existence is independent of the sampling step, even when
the stability estimate is unavailable at the requested step. -/
lemma benchmark_products_ray (hdt : 0 < dt) :
    benchmarkProducts dt = Ioi (2 / 25) := by
  apply Set.Subset.antisymm (fun _ hz => benchmark_strict hdt hz)
  have hd : (0 : ℝ) < 1 / 16 := by norm_num
  rw [← benchmark_stable_ray hd le_rfl]
  intro z hz
  obtain ⟨T, ht, k, hm⟩ := stableBenchmark_subset _ hz
  have h := benchmark_inputs hdt
  refine ⟨T, ht, k, ?_⟩
  rw [exportProducts_eq _ _ _ _ _ _ h.current h.density ht h.heat h.efficiency hd _] at hm
  rw [exportProducts_eq _ _ _ _ _ _ h.current h.density ht h.heat h.efficiency hdt _]
  exact hm

/-- The infimum remains sharp when both stability and funding are required. -/
lemma stable_benchmark_isGLB (hdt : 0 < dt) (hs : dt ≤ 1 / 16) :
    IsGLB (stableBenchmarkProducts dt) (2 / 25) := by
  rw [benchmark_stable_ray hdt hs]
  exact isGLB_Ioi

end ClassicalMechanics.DirectConverter
