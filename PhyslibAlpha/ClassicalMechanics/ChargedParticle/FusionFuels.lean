/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module


public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.MaxwellianLawson
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Four peak models for fusion heating

The combined primary D-D rate has an exact algebraic optimizing temperature.

## i. Overview

Use keV, barns, total ion density in units of 10²⁰ per cubic metre and seconds.
Use mass numbers for masses in atomic mass units. At unit relative energy and
unit reduced mass use 439300 m/s, hence a rate factor 0.004393 after converting
barns and density. Electrons and ions have a common temperature. All charged
product energy thermalizes. Neutrons escape. No secondary reactions are included.

Use equal ion fractions for unlike reactants and pure deuterium for D-D.
Each unlike channel has pair factor 1/4, each like channel 1/2. The heat capacity
per ion is 3/2 times one plus the mean charge, including the electron contribution.

The peak locations and heights come from Table 1.2. Shapes 3, 1, 1, 7 and 9
are illustrative choices guided by the cross sections at 100 keV. They are coarse,
particularly for D-D. The p-B model omits the narrow low-energy resonance.
No bound on the discrepancy from measured cross sections is assumed or proved.

## ii. Key results

- `dd_stationary` reduces optimization of the two primary branches to a quintic.
- `dd_optimal` isolates the unique maximizing temperature.

## iii. Table of contents

- A. Reaction channels
- B. Stationarity of the D-D sum
- C. Isolation of the root

## iv. References

* [ref: atzeni_2004_inertial_fusion] Tables 1.1 and 1.2 and reactions 1.39 to 1.41
  for energies and cross sections. D-T and D-D use rounded charged energies.
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.DirectConverter

open Real Set

/-!

## A. Reaction channels

-/

/-- Rate conversion for reduced mass m in atomic mass units. -/
def rateScale (m : ℝ) : ℝ := 0.004393 / √m

/-- Deuterium and tritium. -/
def dtChannel : FusionChannel :=
  ⟨rateScale (6 / 5), 5, 64, 3, 3500 / 4 / 3,
    by unfold rateScale; positivity, by norm_num, by norm_num, by decide, by norm_num⟩

/-- Deuterium and helium-3. -/
def dHeChannel : FusionChannel :=
  ⟨rateScale (6 / 5), 0.9, 250, 7, 18350 / 4 / 3.75,
    by unfold rateScale; positivity, by norm_num, by norm_num, by decide, by norm_num⟩

/-- Protons and boron-11. -/
def pBChannel : FusionChannel :=
  ⟨rateScale (11 / 12), 1.2, 550, 9, 8680 / 4 / 6,
    by unfold rateScale; positivity, by norm_num, by norm_num, by decide, by norm_num⟩

/-- Deuterium with deuterium, producing tritium and a proton. -/
def ddProton : FusionChannel :=
  ⟨rateScale 1, 0.096, 1250, 1, 4040 / 2 / 3,
    by unfold rateScale; positivity, by norm_num, by norm_num, by decide, by norm_num⟩

/-- Deuterium with deuterium, producing helium-3 and a neutron. -/
def ddNeutron : FusionChannel :=
  ⟨rateScale 1, 0.11, 1750, 1, 820 / 2 / 3,
    by unfold rateScale; positivity, by norm_num, by norm_num, by decide, by norm_num⟩

/-- Total primary D-D yield at one common temperature. -/
def ddYield (T : ℝ) : ℝ := channelYield ddProton T + channelYield ddNeutron T

/-!

## B. Stationarity of the D-D sum

-/

/-- Temperature dependence of a channel with shape one. -/
def broadPeak (q T : ℝ) : ℝ := √T / (q + T) ^ 3

lemma broad_peak_deriv {q T : ℝ} (hq : 0 < q) (ht : 0 < T) :
    HasDerivAt (broadPeak q) ((q - 5 * T) / (2 * √T * (q + T) ^ 4)) T := by
  have h := ((hasDerivAt_id' T).sqrt ht.ne').div
    (((hasDerivAt_id' T).const_add q).pow 3) (by dsimp; positivity)
  convert h using 1
  · rfl
  · norm_num [Pi.pow_apply]
    field_simp
    rw [sq_sqrt ht.le]
    ring

/-- Common positive multiplier removed in the D-D optimization. -/
def ddScale : ℝ := 4 * rateScale 1 * exp 1 / (300 * √π)

lemma dd_yield_eq :
    ddYield = fun T => ddScale * (19392 * 1250 ^ 2 * broadPeak 1250 T +
      4510 * 1750 ^ 2 * broadPeak 1750 T) := by
  funext T
  rcases le_or_gt T 0 with h | h
  · simp [ddYield, channelYield, peakYield, broadPeak, sqrt_eq_zero_of_nonpos h]
  norm_num [ddYield, channelYield, peakYield, ddProton, ddNeutron, ddScale, broadPeak,
    Nat.factorial]
  field_simp
  rw [sq_sqrt h.le]
  ring

/-- Nonconstant part of the stationarity polynomial after clearing denominators. -/
def ddPolynomial (T : ℝ) : ℝ :=
  188392558593750000 * T + 916721093750000 * T ^ 2 + 974484875000 * T ^ 3 +
    430000350 * T ^ 4 + 70579 * T ^ 5

lemma dd_stationary {T : ℝ} (ht : 0 < T) (h : IsMaxOn ddYield (Ioi 0) T) :
    ddPolynomial T = 132555766601562500000 := by
  rw [dd_yield_eq] at h
  have hd := (h.isLocalMax (Ioi_mem_nhds ht)).hasDerivAt_eq_zero
    ((((broad_peak_deriv (by norm_num : (0 : ℝ) < 1250) ht).const_mul (19392 * 1250 ^ 2)).add
      ((broad_peak_deriv (by norm_num : (0 : ℝ) < 1750) ht).const_mul (4510 * 1750 ^ 2))).const_mul
        ddScale)
  have hc : 0 < ddScale := by unfold ddScale rateScale; positivity
  have he := (mul_eq_zero.mp hd).resolve_left hc.ne'
  field_simp at he
  unfold ddPolynomial
  linear_combination -he / 3125000

/-!

## C. Isolation of the root

-/

lemma dd_increasing : StrictMonoOn ddPolynomial (Ioi 0) := by
  intro x hx y _ h
  have hx' : 0 < x := hx
  unfold ddPolynomial
  gcongr

/-- Every maximizing temperature lies in this rational interval, in keV. -/
lemma dd_bracket {T : ℝ} (ht : 0 < T) (h : IsMaxOn ddYield (Ioi 0) T) :
    T ∈ Ioo (262.69782 : ℝ) 262.69784 := by
  have he := dd_stationary ht h
  constructor
  · apply (dd_increasing.lt_iff_lt (by norm_num) ht).mp
    rw [he]
    norm_num [ddPolynomial]
  · apply (dd_increasing.lt_iff_lt ht (by norm_num)).mp
    rw [he]
    norm_num [ddPolynomial]

/-- There is exactly one maximizing temperature for the combined D-D rate. -/
lemma dd_optimal : ∃! T : ℝ, 0 < T ∧ IsMaxOn ddYield (Ioi 0) T := by
  obtain ⟨T, ht, hm⟩ := pair_optimal ddProton ddNeutron
    (by norm_num [burnOptimum, ddProton, ddNeutron])
  have hp := (optimum_pos ddProton).trans_le ht.1
  have h : IsMaxOn ddYield (Ioi 0) T := fun _ hy => hm _ hy
  refine ⟨T, ⟨hp, h⟩, fun t hy => ?_⟩
  exact dd_increasing.injOn hy.1 hp
    ((dd_stationary hy.1 hy.2).trans (dd_stationary hp h).symm)

end ClassicalMechanics.DirectConverter
