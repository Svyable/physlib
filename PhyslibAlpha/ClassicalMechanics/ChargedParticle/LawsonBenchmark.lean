/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module


public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.GlobalLawson
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Exact optimum for a one-species burn model

The global Lawson threshold is 2/25, with a unique limiting temperature and count.

## i. Overview

Use the normalized example from the coupled stability tests. At unit density
one escaping group has stopping voltage four and unit current per temperature.
Reactivity is fifteen times the smaller of temperature and one, plus temperature.
The extraction current limit is two. The plant has no independent generator.
All parameters are illustrative and the reactivity curve is synthetic.

A sum of nonnegative losses compares the allowance to 25/2 times temperature.
It vanishes only at temperature one with one stage. The ideal collector voltage
then coincides with the stopping voltage, so positive export requires a product
strictly above 2/25. Temperature four has a larger threshold of 2/3.

## ii. Key results

- `benchmark_loss` separates temperature, radiation, stage and current losses.
- `benchmark_equality_iff` identifies the unique limiting temperature and count.
- `benchmark_global_isGLB` proves the global bound for actual funded operation.

## iii. Table of contents

- A. Normalized example
- B. Loss identity
- C. Global bound

## iv. References

* This example uses the balance of `PlasmaResponse` and the optimization
  problem of `GlobalLawson`.
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.DirectConverter

/-!

## A. Normalized example

-/

/-- Unit-density example with the confinement time supplied separately. -/
def benchmarkBurn : Burn := ⟨1, 1, 1, 1, fun t => 15 * min t 1 + t, 1⟩

/-- Fixed and stage loads are each one half, with heat fraction 1/8 and draw 3/8. -/
def benchmarkPlant : Plant := ⟨0, 1 / 2, 1 / 2, 1 / 8, 3 / 8⟩

/-- Stopping voltage of the single group. -/
def benchmarkVoltage (_ : Unit) : ℝ := 4

/-- Escape current per unit temperature. -/
def benchmarkCurrent (_ : Unit) : ℝ := 1

/-- The allowance before dividing stored energy by it. -/
def benchmarkAllowance (k : ℕ) (T : ℝ) : ℝ :=
  lawsonAllowance benchmarkBurn (sourceGain benchmarkVoltage benchmarkCurrent) 1 T
    (generationLimit benchmarkVoltage benchmarkCurrent benchmarkPlant k 2 T) 0

/-- All positive-export products with variable temperature, count and voltage. -/
def benchmarkProducts (dt : ℝ) : Set ℝ :=
  globalProducts benchmarkVoltage benchmarkCurrent benchmarkPlant 2 benchmarkBurn 0 1 dt

lemma benchmark_inputs {dt : ℝ} (hd : 0 < dt) :
    LawsonInputs benchmarkVoltage benchmarkCurrent benchmarkPlant benchmarkBurn 1 dt :=
  ⟨by intro j; norm_num [benchmarkVoltage], by intro j; norm_num [benchmarkCurrent],
    by norm_num [benchmarkPlant], by norm_num, by norm_num [benchmarkBurn],
    by norm_num [benchmarkBurn], hd⟩

lemma benchmark_capacity {k : ℕ} (hk : 1 ≤ k) :
    capacity benchmarkVoltage benchmarkCurrent k = 4 := by
  have h := (zero_loss_iff benchmarkVoltage benchmarkCurrent k
    (by intro j; norm_num [benchmarkVoltage]) (by intro j; norm_num [benchmarkCurrent])).mpr
    (by simpa [activeLevels, benchmarkVoltage, benchmarkCurrent] using hk)
  simpa [benchmarkVoltage, benchmarkCurrent] using (sub_eq_zero.mp h).symm

lemma benchmark_generation {k : ℕ} (hk : 1 ≤ k) {T : ℝ} (ht : 0 ≤ T) :
    generationLimit benchmarkVoltage benchmarkCurrent benchmarkPlant k 2 T =
      T / 2 - (1 + k) / 2 + 2 * min T 2 := by
  have h : (0 : ℝ) ≤ 1 / 2 * min T 2 :=
    mul_nonneg (by norm_num) (le_min ht (by norm_num))
  rw [generationLimit, benchmark_capacity hk]
  norm_num [bypass, demand, sourceGain, recoveryWeight, margin, saturationDrive,
    benchmarkPlant, benchmarkVoltage, benchmarkCurrent]
  rw [max_eq_right h]
  ring

/-!

## B. Loss identity

-/

lemma benchmark_radiation {T : ℝ} (ht : 0 ≤ T) : min T 1 ≤ Real.sqrt T := by
  have hm : (0 : ℝ) ≤ min T 1 := le_min ht zero_le_one
  rw [Real.le_sqrt hm ht, sq]
  exact (mul_le_of_le_one_right hm (min_le_right _ _)).trans (min_le_left _ _)

/-- Every term on the right is nonnegative when k is positive. -/
lemma benchmark_loss {k : ℕ} (hk : 1 ≤ k) {T : ℝ} (ht : 0 ≤ T) :
    25 / 2 * T - benchmarkAllowance k T =
      Real.sqrt T - min T 1 + 13 * (T - min T 1) + (1 - min T 1) +
      ((k : ℝ) - 1) / 2 + 2 * (T - min T 2) := by
  rw [benchmarkAllowance, benchmark_generation hk ht]
  norm_num [lawsonAllowance, burnSurplus, benchmarkBurn, sourceGain,
    benchmarkVoltage, benchmarkCurrent]
  ring

/-- A thermal-only design falls strictly short of the optimal allowance per temperature. -/
lemma benchmark_bypass_loss (T : ℝ) :
    25 / 2 * T - benchmarkAllowance 0 T = 15 * (T - min T 1) + Real.sqrt T + 1 / 2 := by
  rw [benchmarkAllowance, generationLimit, capacity_zero]
  norm_num [lawsonAllowance, burnSurplus, benchmarkBurn, sourceGain, bypass,
    demand, benchmarkPlant, benchmarkVoltage, benchmarkCurrent]
  ring

lemma benchmark_bound (k : ℕ) {T : ℝ} (ht : 0 ≤ T) :
    benchmarkAllowance k T ≤ 25 / 2 * T := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · linarith [benchmark_bypass_loss T, min_le_left T 1, Real.sqrt_nonneg T]
  · have h : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith [benchmark_loss hk ht, benchmark_radiation ht, min_le_left T 1,
      min_le_right T 1, min_le_left T 2]

/-- Only one temperature and one count can minimize the limiting ratio. -/
lemma benchmark_equality_iff (k : ℕ) {T : ℝ} (ht : 0 ≤ T) :
    benchmarkAllowance k T = 25 / 2 * T ↔ T = 1 ∧ k = 1 := by
  constructor
  · intro he
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · linarith [benchmark_bypass_loss T, min_le_left T 1, Real.sqrt_nonneg T]
    · have h : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hl := benchmark_loss hk ht
      have hr := benchmark_radiation ht
      have h₁ := min_le_left T 1
      have h₂ := min_le_right T 1
      have h₃ := min_le_left T 2
      have heq : (k : ℝ) = 1 := by linarith
      exact ⟨by linarith, by exact_mod_cast heq⟩
  · rintro ⟨rfl, rfl⟩
    have h := benchmark_loss (k := 1) (by norm_num) (T := 1) (by norm_num)
    norm_num at h ⊢
    linarith

/-!

## C. Global bound

-/

lemma benchmark_strict {dt z : ℝ} (hd : 0 < dt) (hz : z ∈ benchmarkProducts dt) :
    2 / 25 < z := by
  obtain ⟨T, ht, k, hp⟩ := hz
  have h := benchmark_inputs hd
  rw [exportProducts_eq _ _ _ _ _ _ h.current h.density ht h.heat h.efficiency hd _] at hp
  have hq : 0 < benchmarkAllowance k T := hp.1
  have hz' : 1 * T / benchmarkAllowance k T < z := hp.2.1
  exact lt_of_le_of_lt ((le_div_iff₀ hq).mpr (by linarith [benchmark_bound k ht.le])) hz'

/-- The optimizing temperature and count yield exactly this half-open interval. -/
lemma benchmark_optimal_band {dt : ℝ} (hd : 0 < dt) :
    exportProducts benchmarkBurn benchmarkVoltage benchmarkCurrent benchmarkPlant 1 2 1 1 dt 0 =
      Set.Ioc (2 / 25) (1 / 11) := by
  have h := benchmark_inputs hd
  rw [exportProducts_eq _ _ _ _ _ _ h.current h.density (by norm_num)
    h.heat h.efficiency hd _, benchmark_generation (by norm_num) (by norm_num)]
  ext z
  norm_num [LawsonBand, burnSurplus, lawsonAllowance, benchmarkBurn, sourceGain,
    benchmarkVoltage, benchmarkCurrent]

lemma benchmark_global_isGLB {dt : ℝ} (hd : 0 < dt) :
    IsGLB (benchmarkProducts dt) (2 / 25) := by
  refine ⟨fun _ hz => (benchmark_strict hd hz).le, ?_⟩
  intro b hb
  apply le_of_forall_gt_imp_ge_of_dense
  intro x hx
  have hm : min x (1 / 11) ∈ benchmarkProducts dt := by
    refine ⟨1, by norm_num, 1, ?_⟩
    rw [benchmark_optimal_band hd]
    exact ⟨lt_min hx (by norm_num), min_le_right _ _⟩
  exact (hb hm).trans (min_le_left _ _)

/-- Exact voltage window at the limiting temperature. The lower edge tends
to four as the product decreases to 2/25. Strict transmission excludes four. -/
lemma benchmark_voltage_iff {dt z v : ℝ} (hd : 0 < dt) (hz : 0 < z) (hv : 0 ≤ v) :
    (∃ E P, 0 < E ∧ Funded benchmarkVoltage benchmarkCurrent benchmarkPlant 1 2 1
      {benchmarkBurn with confinement := z} dt {v} E P) ↔
      z ≤ 1 / 11 ∧ 2 / z - 21 < v ∧ v < 4 := by
  have hg : generation benchmarkVoltage benchmarkCurrent benchmarkPlant 1 2 1 {v} =
      (if v < 4 then v else 0) / 2 - 1 / 2 := by
    rw [generation_eq, strictPower_singleton _ _ hv]
    norm_num [bypass, sourceGain, demand, recoveryWeight, margin, saturationDrive, power,
      benchmarkPlant, benchmarkCurrent, benchmarkVoltage]
    by_cases h : v < 4 <;> simp [h]
    ring
  have hc : cooling {benchmarkBurn with confinement := z}
      (sourceGain benchmarkVoltage benchmarkCurrent) 1 = 1 / z - 11 := by
    norm_num [cooling, sourceGain, benchmarkBurn, benchmarkVoltage, benchmarkCurrent]
    ring
  have hfund (E P : ℝ) := funded_iff benchmarkVoltage benchmarkCurrent benchmarkPlant 1 2 1
    {benchmarkBurn with confinement := z} dt (by norm_num [benchmarkBurn]) hd {v} E P
  have hz2 : 2 / z = 1 / z + 1 / z := by ring
  have hoff : 11 ≤ 1 / z ↔ z ≤ 1 / 11 := by
    rw [le_div_iff₀ hz, le_div_iff₀' (by norm_num : (0 : ℝ) < 11)]
  constructor
  · rintro ⟨E, P, he, hf⟩
    rw [hfund, hc, hg] at hf
    dsimp only [benchmarkBurn] at hf
    split at hf
    next h => exact ⟨hoff.mp (by linarith), by linarith [hz2], h⟩
    next => linarith
  · rintro ⟨ht, hl, hu⟩
    refine ⟨v / 2 - 1 / 2 - (1 / z - 11), 1 / z - 11, by linarith [hz2], ?_⟩
    rw [hfund, hc, hg, ite_eq_left hu, sub_sub_cancel]
    exact ⟨sub_le_self _ (sub_nonneg.mpr (hoff.mpr ht)), rfl, one_mul _⟩

end ClassicalMechanics.DirectConverter
