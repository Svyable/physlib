/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.FuelCertificates
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# A sharp radiation boundary for proton-boron fuel

## i. Overview

Take a fully ionized plasma at a common temperature in keV. Write r for the
proton to boron number ratio. With boron density as reference, electron density
is r + 5 and the charge-squared sum is r + 25. Divide heating and radiation
by the squared boron density and the square root of temperature. The remaining
radiation cost per reacting pair is proportional to r + 30 + 125/r.

Use the proton-boron rate fit on 50 to 500 keV with its separate narrow resonance.
Assume full charged-energy deposition. The coefficient 0.3333 is illustrative.
The classical square-root law omits relativistic and electron-electron corrections,
opacity, impurities and other loss mechanisms. The small positive margin found
here cannot establish an experimental ignition window.

## ii. Key results

- `boron_threshold_iff` gives the exact radiation cutoff over temperature and ratio.
- `boron_discriminant` eliminates composition at fixed confinement product.
- `boron_switch` compares equal fractions, a proton-rich witness and higher losses.

## iii. Table of contents

- A. Smooth and resonant heating
- B. Optimizing composition
- C. Finite confinement

## iv. References

* S. Atzeni and J. Meyer-ter-Vehn, The Physics of Inertial Fusion, page 19,
  equation 1.65 and table 1.3. [ref: atzeni_2004_inertial_fusion]
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.DirectConverter

open Real Set

/-!

## A. Smooth and resonant heating

-/

/-- Energy-weighted contribution of the 148 keV resonance per square root of T. -/
def boronResonance (T : ℝ) : ℝ := 8680 * 0.541 * exp (-(148 / T)) / T ^ 2

/-- Full fit yield per reacting pair, normalized by the square root of T. -/
def boronHeating (T : ℝ) : ℝ := fitNet boronFit 0 T + boronResonance T

/-- Temperature range of the published proton-boron fit in keV. -/
def boronRange : Set ℝ := Icc 50 500

lemma resonance_cap {T : ℝ} (ht : 0 < T) : boronResonance T ≤ 0.12 := by
  let x := 74 / T
  have hx : 0 < x := by unfold x; positivity
  have he : x * exp (-x) ≤ 1 / 2.7 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by norm_num), one_mul]
    have h : x ≤ exp (x - 1) := by linarith [add_one_le_exp (x - 1)]
    calc
      _ ≤ exp (x - 1) * exp 1 := mul_le_mul h (by linarith [exp_one_gt_d9])
        (by norm_num) (exp_pos _).le
      _ = _ := by rw [← exp_add, sub_add_cancel]
  have hb := pow_le_pow_left₀ (by positivity) he 2
  have hid : boronResonance T = 8680 * 0.541 / 74 ^ 2 * (x * exp (-x)) ^ 2 := by
    rw [boronResonance, show -(148 / T) = -x + -x by unfold x; ring, exp_add]
    unfold x
    ring
  rw [hid]
  linarith

lemma boron_cap {T : ℝ} (ht : T ∈ boronRange) : boronHeating T ≤ 17.87 := by
  unfold boronHeating
  linarith [boron_bounds.1 T ht, resonance_cap (by linarith [ht.1] : 0 < T)]

lemma boron_witness : 17.685 ≤ boronHeating 295 := by
  have hw : checkWitness boronFit 0 17659000 ⟨2950000, 9130233, 0⟩ = true := by
    decide +kernel
  have he := witness_sound _ hw
  norm_num at he
  rw [boronHeating, boronResonance]
  linarith [add_one_le_exp (-(148 / 295))]

/-!

## B. Optimizing composition

-/

/-- Heating surplus after radiation with coefficient β, before transport. -/
def boronSurplus (β T r : ℝ) : ℝ :=
  r * boronHeating T - β * (r + 5) * (r + 25)

/-- Global radiation coefficient at the boundary of positive heating. -/
def boronCutoff : ℝ := sSup (boronHeating '' boronRange) / (30 + 2 * √125)

lemma boron_ratio_loss (β T r : ℝ) :
    boronSurplus β T r =
      r * (boronHeating T - β * (30 + 2 * √125)) - β * (r - √125) ^ 2 := by
  rw [boronSurplus]
  linear_combination β * sq_sqrt (by norm_num : (0 : ℝ) ≤ 125)

lemma boron_ratio_optimal {β : ℝ} (hb : 0 ≤ β) (T : ℝ) :
    (∃ r : ℝ, 0 < r ∧ 0 < boronSurplus β T r) ↔ β * (30 + 2 * √125) < boronHeating T := by
  constructor
  · rintro ⟨r, hr, hs⟩
    rw [boron_ratio_loss] at hs
    exact sub_pos.mp (pos_of_mul_pos_right (lt_of_le_of_lt
      (mul_nonneg hb (sq_nonneg _)) (sub_pos.mp hs)) hr.le)
  · intro h
    refine ⟨√125, by positivity, ?_⟩
    rw [boron_ratio_loss, sub_self, zero_pow (by decide : 2 ≠ (0 : ℕ)), mul_zero, sub_zero]
    exact mul_pos (by positivity) (sub_pos.mpr h)

lemma boron_bounded : BddAbove (boronHeating '' boronRange) := by
  refine ⟨17.87, ?_⟩
  rintro _ ⟨T, ht, rfl⟩
  exact boron_cap ht

lemma boron_heating_nonempty : (boronHeating '' boronRange).Nonempty :=
  ⟨boronHeating 295, 295, by norm_num [boronRange], rfl⟩

/-- The cutoff uses a common temperature for the smooth and narrow components. -/
lemma boron_threshold_iff {β : ℝ} (hb : 0 ≤ β) :
    (∃ T ∈ boronRange, ∃ r : ℝ, 0 < r ∧ 0 < boronSurplus β T r) ↔ β < boronCutoff := by
  rw [boronCutoff, lt_div_iff₀ (by positivity)]
  constructor
  · rintro ⟨T, ht, he⟩
    exact ((boron_ratio_optimal hb T).mp he).trans_le
      (le_csSup boron_bounded ⟨T, ht, rfl⟩)
  · intro h
    by_contra hn
    apply h.not_ge
    apply csSup_le boron_heating_nonempty
    rintro _ ⟨T, ht, rfl⟩
    exact le_of_not_gt (fun he => hn ⟨T, ht, (boron_ratio_optimal hb T).mpr he⟩)

lemma boron_cutoff_bounds : boronCutoff ∈ Ioo (0.337 : ℝ) 0.342 := by
  have hl : (11.18 : ℝ) < √125 := by rw [lt_sqrt (by norm_num)]; norm_num
  have hu : √125 < 11.19 := by rw [sqrt_lt (by norm_num) (by norm_num)]; norm_num
  have hm : boronHeating 295 ≤ sSup (boronHeating '' boronRange) :=
    le_csSup boron_bounded ⟨295, by norm_num [boronRange], rfl⟩
  have hn : sSup (boronHeating '' boronRange) ≤ 17.87 := by
    apply csSup_le boron_heating_nonempty
    rintro _ ⟨T, ht, rfl⟩
    exact boron_cap ht
  rw [boronCutoff, mem_Ioo, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> linarith [boron_witness]

/-!

## C. Finite confinement

-/

/-- Positive heating after transport at total-ion product z in 10²⁰ s/m³.
Heat capacity counts all ions and the neutralizing electrons. -/
def BoronBurn (β T z r : ℝ) : Prop :=
  3 * (r + 1) * (r + 3) * √T < z * boronSurplus β T r

lemma positive_quadratic {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    (∃ r : ℝ, 0 < r ∧ a * r ^ 2 + c < b * r) ↔ 0 < b ∧ 4 * a * c < b ^ 2 := by
  constructor
  · rintro ⟨r, hr, hs⟩
    have hb : 0 < b * r := lt_trans (by positivity) hs
    refine ⟨pos_of_mul_pos_left hb hr.le, ?_⟩
    nlinarith only [sq_nonneg (2 * a * r - b), mul_lt_mul_of_pos_left hs ha]
  · rintro ⟨hb, hd⟩
    refine ⟨b / (2 * a), by positivity, ?_⟩
    field_simp
    linarith

/-- Eliminate the ratio at fixed temperature and product. The leading and
constant costs are positive. Equality in the discriminant gives no strict burn. -/
lemma boron_discriminant {β T z : ℝ} (hb : 0 ≤ β) (ht : 0 < T) (hz : 0 < z) :
    (∃ r : ℝ, 0 < r ∧ BoronBurn β T z r) ↔
      0 < z * (boronHeating T - 30 * β) - 12 * √T ∧
      4 * (z * β + 3 * √T) * (125 * z * β + 9 * √T) <
        (z * (boronHeating T - 30 * β) - 12 * √T) ^ 2 := by
  rw [← positive_quadratic (by positivity : 0 < z * β + 3 * √T)
    (by positivity : 0 < 125 * z * β + 9 * √T)]
  apply exists_congr
  intro r
  apply and_congr_right
  intro _
  unfold BoronBurn boronSurplus
  constructor <;> intro h <;> linarith

lemma boron_ratio_witness : BoronBurn 0.3333 295 3400 11 := by
  have hu : √(295 : ℝ) < 17.18 := by rw [sqrt_lt (by norm_num) (by norm_num)]; norm_num
  unfold BoronBurn boronSurplus
  linarith [boron_witness]

/-- At one illustrative classical coefficient the equal mixture fails throughout
the range while an 11 to 1 mixture works at 295 keV. A larger coefficient
blocks every positive mixture even before charging for transport. -/
lemma boron_switch :
    (∀ T ∈ boronRange, boronSurplus 0.3333 T 1 < 0) ∧
    BoronBurn 0.3333 295 3400 11 ∧
    ∀ T ∈ boronRange, ∀ r : ℝ, 0 < r → boronSurplus 0.342 T r ≤ 0 := by
  refine ⟨?_, boron_ratio_witness, ?_⟩
  · intro T ht
    unfold boronSurplus
    linarith [boron_cap ht]
  · intro T ht r hr
    by_contra! h
    exact (not_lt.mpr boron_cutoff_bounds.2.le)
      ((boron_threshold_iff (by norm_num : (0 : ℝ) ≤ 0.342)).mp ⟨T, ht, r, hr, h⟩)

/-- All products allowing strict burn at some positive composition. -/
def boronProducts (β : ℝ) : Set ℝ :=
  {z | 0 < z ∧ ∃ T ∈ boronRange, ∃ r : ℝ, 0 < r ∧ BoronBurn β T z r}

lemma boron_products_iff {β : ℝ} (hb : 0 ≤ β) :
    (boronProducts β).Nonempty ↔ β < boronCutoff := by
  rw [← boron_threshold_iff hb]
  constructor
  · rintro ⟨z, hz, T, ht, r, hr, he⟩
    have ht' : 0 < T := by linarith [ht.1]
    exact ⟨T, ht, r, hr, pos_of_mul_pos_right
      (lt_trans (by positivity) (show 3 * (r + 1) * (r + 3) * √T < z * boronSurplus β T r
        from he)) hz.le⟩
  · rintro ⟨T, ht, r, hr, he⟩
    let w := 3 * (r + 1) * (r + 3) * √T
    have hw : 0 ≤ w := by unfold w; positivity
    refine ⟨(w + 1) / boronSurplus β T r, by positivity, T, ht, r, hr, ?_⟩
    rw [BoronBurn, div_mul_cancel₀ _ he.ne']
    exact lt_add_one w

lemma boron_floor {z : ℝ} (hz : z ∈ boronProducts 0.3333) : 700 < z := by
  obtain ⟨hz, T, ht, r, hr, he⟩ := hz
  have ht' : 0 < T := by linarith [ht.1]
  have hs : 7 ≤ √T := (le_sqrt (by norm_num) ht'.le).mpr (by linarith [ht.1])
  unfold BoronBurn at he
  have hp := pos_of_mul_pos_right (lt_trans (by positivity) he) hz.le
  by_contra! h
  have hl := he.trans_le (mul_le_mul_of_nonneg_right h hp.le)
  have hx := mul_le_mul_of_nonneg_left hs (show 0 ≤ 3 * (r + 1) * (r + 3) by positivity)
  have hy := mul_le_mul_of_nonneg_left (boron_cap ht) hr.le
  unfold boronSurplus at hl
  linarith only [hl, hx, hy, sq_nonneg (508.62 * r - 5425.7)]

/-- Finite global confinement bounds over the continuum of temperatures and ratios. -/
lemma boron_global :
    ∃ z ∈ Icc (700 : ℝ) 3400, IsGLB (boronProducts 0.3333) z := by
  have hw : (3400 : ℝ) ∈ boronProducts 0.3333 :=
    ⟨by norm_num, 295, by norm_num [boronRange], 11, by norm_num, boron_ratio_witness⟩
  have hb : (700 : ℝ) ∈ lowerBounds (boronProducts 0.3333) := fun _ hz => (boron_floor hz).le
  have hg := isGLB_csInf (show (boronProducts 0.3333).Nonempty from ⟨_, hw⟩) ⟨_, hb⟩
  exact ⟨_, ⟨hg.2 hb, hg.1 hw⟩, hg⟩

end ClassicalMechanics.DirectConverter
