/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module


public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.SustainedConversion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Temperature response of a confined plasma

The escape channel links the plasma heat balance to the multistage plant.

## i. Overview

Use one temperature T at fixed density and volume, with stored energy C T.
The fusion term counts only energy deposited in this plasma. Its coefficient
includes the density product, volume and energy deposited per reaction.
Radiation scales with the square root of T. The confinement time covers only
transport other than the explicitly modelled escape channel.

Each escaping group has a fixed stopping voltage U and current T times I.
Its power leaves the plasma before any current limitation. Bypassed particles
still enter the plant heat cycle. The state consists of T and deposited heater
power P. Both updates use the old state, with one cycle of electrical delay.
A positive time step divided by C sets the thermal response factor.

This is a discrete model in consistent units. The reactivity curve and escape
spectrum are inputs. Positive heat capacity and confinement time are required
for physical use. The heater efficiency is between zero and one.

## ii. Key results

- `energy_increment` tracks all four plasma power channels over one step.
- `plasmaCycle_eq` derives the feedback map from the plant ledger.
- `fusion_required` gives a necessary fuel budget at a sustained point.

## iii. Table of contents

- A. Power channels
- B. Coupling to the converter
- C. Fuel requirement

## iv. References

* Dale M. Meade, Q, Break-even and the nτE Diagram for Transient Fusion Plasmas,
  [equations (1) and (2)](https://www.osti.gov/servlets/purl/4579#page=2).
  [ref: meade_transient_plasma] The channel split and sampled feedback are model choices.
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.DirectConverter

/-!

## A. Power channels

-/

/-- Parameters of a uniform plasma with a separate longitudinal escape channel. -/
structure Burn where
  /-- Heat capacity at fixed particle inventory. -/
  capacity : ℝ
  /-- Confinement time for residual transport. -/
  confinement : ℝ
  /-- Radiation coefficient including density and volume. -/
  radiation : ℝ
  /-- Deposited fusion power per unit of reactivity. -/
  fuel : ℝ
  /-- Reactivity as a function of temperature. -/
  reactivity : ℝ → ℝ
  /-- Fraction of electrical heater power deposited in the plasma. -/
  efficiency : ℝ

variable (B : Burn) {ι : Type*} [Fintype ι] (U I : ι → ℝ)

/-- Total plasma losses less deposited fusion power, with escape slope G. -/
def cooling (G T : ℝ) : ℝ :=
  (B.capacity / B.confinement + G) * T + B.radiation * Real.sqrt T -
    B.fuel * B.reactivity T

/-- Advance temperature using deposited heater power P and cycle duration dt. -/
def advanceTemperature (dt T P : ℝ) : ℝ :=
  T + dt / B.capacity * (P + B.fuel * B.reactivity T -
    B.capacity * T / B.confinement - B.radiation * Real.sqrt T -
    ∑ i, U i * (T * I i))

/-- The charge admitted to the converter does not affect the plasma energy debit. -/
lemma energy_increment (dt T P : ℝ) (hc : 0 < B.capacity) :
    B.capacity * (advanceTemperature B U I dt T P - T) =
      dt * (P - cooling B (sourceGain U I) T) := by
  have he : ∑ i, U i * (T * I i) = sourceGain U I * T := by
    rw [sourceGain, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [advanceTemperature, add_sub_cancel_left, he, ← mul_assoc, mul_div_cancel₀ _ hc.ne',
    cooling]
  ring

/-!

## B. Coupling to the converter

-/

/-- Simultaneous thermal and electrical update with net cooling D and return F. -/
def thermalStep (D F : ℝ → ℝ) (h : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 + h * (z.2 - D z.1), F z.1)

/-- Equilibrium requires deposited power to match both cooling and electrical return. -/
lemma thermal_fixed_iff (D F : ℝ → ℝ) {h : ℝ} (hh : 0 < h) (T P : ℝ) :
    thermalStep D F h (T, P) = (T, P) ↔ D T = P ∧ F T = P := by
  simp [thermalStep, hh.ne', sub_eq_zero, eq_comm]

variable (A : Plant) (k : ℕ) (s : Finset ℝ) (J E : ℝ)

/-- Closed cycle with extraction ceiling J and requested export E. -/
def plasmaCycle (dt : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (advanceTemperature B U I dt z.1 z.2,
    B.efficiency * heaterCycle U I A k s J E z.1)

/-- Temperature drives the escape currents, with plant recirculation and stage costs
deducted before conversion of electricity to plasma heat. -/
lemma plasmaCycle_eq (dt : ℝ) (hc : 0 < B.capacity) :
    plasmaCycle B U I A k s J E dt =
      thermalStep (cooling B (sourceGain U I))
        (fun T => B.efficiency * heaterStep (A.heat * sourceGain U I)
          (margin A * strictPower U I s) (saturationDrive I J) (demand A k E) T)
        (dt / B.capacity) := by
  funext z
  rw [plasmaCycle, heaterCycle_eq]
  refine Prod.ext ?_ rfl
  dsimp only [thermalStep]
  rw [← sub_eq_iff_eq_add', div_mul_eq_mul_div, eq_div_iff hc.ne', mul_comm]
  exact energy_increment B U I dt z.1 z.2 hc

/-!

## C. Fuel requirement

-/

/-- At positive heater return, fusion must at least cover residual transport,
radiation and net electrical demand. This lower bound drops conversion losses. -/
lemma fusion_required {T P dt : ℝ} (hc : 0 < B.capacity) (hd : 0 < dt)
    (hT : 0 ≤ T) (hP : 0 < P) (he : 0 < B.efficiency) (he1 : B.efficiency ≤ 1)
    (hU : ∀ i, 0 ≤ U i) (hI : ∀ i, 0 ≤ I i) (hr : 0 ≤ A.recirculation)
    (hm : 0 ≤ margin A) (hfix : plasmaCycle B U I A k s J E dt (T, P) = (T, P)) :
    B.capacity / B.confinement * T + B.radiation * Real.sqrt T + demand A k E ≤
      B.fuel * B.reactivity T := by
  rw [plasmaCycle_eq B U I A k s J E dt hc, thermal_fixed_iff _ _ (div_pos hd hc)] at hfix
  obtain ⟨hcold, hpower⟩ := hfix
  dsimp only [heaterStep] at hpower
  have hpos := pos_of_mul_pos_right (hpower.trans_gt hP) he.le
  rw [max_eq_right (lt_of_not_ge fun h => hpos.not_ge (max_le le_rfl h)).le] at hpower
  have hret := mul_le_mul_of_nonneg_right he1
    (show 0 ≤ _ from (pos_of_mul_pos_right (hpower.trans_gt hP) he.le).le)
  rw [hpower, one_mul] at hret
  obtain ⟨t, _, ht⟩ := capacity_attained U I s.card
  have hb : strictPower U I s ≤ sourceGain U I :=
    (strictPower_le_capacity U I s.card hI le_rfl).trans
      (ht.trans_le (layout_le_incident U I hU hI t))
  have hg : 0 ≤ sourceGain U I := Finset.sum_nonneg fun i _ => mul_nonneg (hU i) (hI i)
  have hp : 0 ≤ strictPower U I s := by
    exact strictPower_nonneg s U I hI
  have hmin := mul_le_mul_of_nonneg_left (min_le_left T (saturationDrive I J))
    (mul_nonneg hm hp)
  have hb' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hm) hT
  unfold cooling at hcold
  unfold margin at hmin hb' hret
  linarith [mul_nonneg (mul_nonneg hr hg) hT]

end ClassicalMechanics.DirectConverter
