/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.PlantBalance
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Space charge and the heater return map

A common current limit reduces the multistage plant balance to a scalar feedback law.

## i. Overview

The state x is electrical heater power for one cycle. The plasma supplies current
x times I at fixed stopping voltages U. This is an assumed linear source response.
Power gain above unity requires a separate energy reservoir such as fuel.

An upstream channel passes a common fraction of each group. Its fixed current limit
divided by total current per heater watt is the saturation drive S. The planar
Child–Langmuir law supplies one possible limit for an extraction gap with negligible
injection speed. It is an input law for that gap, separate from the retarding stages.
The model assumes ideal current sharing and thermal collection of all bypassed power.
Electrical costs of the channel must be included in the plant loads.

After paying auxiliaries and a requested export, positive remaining power funds the
next heater cycle. A deficit shuts the heater down. No external electrical supply
is assumed when the plant's other generation is zero. The model does not describe
startup, the plasma burn law or the time evolution of a space charge distribution.

## ii. Key results

- `admitted_current` verifies the current ceiling including its equality case.
- `heaterCycle_eq` derives the return map with proportional recirculation.
- `passive_gain_le_one` bounds the return from a passive source.

## iii. Table of contents

- A. Extraction current
- B. Recirculating power
- C. Passive sources

## iv. References

* P. Yeates, J. T. Costello and E. T. Kennedy, The DCU laser ion source, equation (5).
  [ref: yeates_2010_ion_source]
* W. L. Barr and R. W. Moir, Test Results on Plasma Direct Converters. [ref: barr_moir_1983]
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.DirectConverter

/-!

## A. Extraction current

-/

/-- Planar current limit at gap voltage V and separation d. The coefficient K
includes the emitting area and the species factor. Physical gaps have d positive. -/
def planarLimit (K V d : ℝ) : ℝ := K * V * Real.sqrt V / d ^ 2

lemma planarLimit_pos {K V d : ℝ} (hK : 0 < K) (hV : 0 < V) (hd : 0 < d) :
    0 < planarLimit K V d :=
  div_pos (mul_pos (mul_pos hK hV) (Real.sqrt_pos.mpr hV)) (pow_pos hd 2)

variable {ι : Type*} [Fintype ι] (U I : ι → ℝ)

/-- Heater power at which the input channel reaches its current limit J.
This interpretation requires positive total current per heater watt. -/
def saturationDrive (J : ℝ) : ℝ := J / ∑ i, I i

lemma admitted_current (hI : 0 < ∑ i, I i) (J x : ℝ) :
    ∑ i, min x (saturationDrive I J) * I i = min (x * ∑ i, I i) J := by
  rw [← Finset.mul_sum, min_mul_of_nonneg _ _ hI.le, saturationDrive,
    div_mul_cancel₀ _ hI.ne']

lemma strictPower_scale_current (s : Finset ℝ) (x : ℝ) :
    strictPower U (fun i => x * I i) s = x * strictPower U I s := by
  unfold strictPower
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

/-!

## B. Recirculating power

-/

/-- Heater power after one cycle. Thermal return has slope a, direct recovery
adds slope b up to saturation S and the residual demand is L. -/
def heaterStep (a b S L x : ℝ) : ℝ := max 0 (a * x + b * min x S - L)

/-- Total incident longitudinal power per watt of electrical heater drive. -/
def sourceGain : ℝ := ∑ i, U i * I i

/-- Electrical load including requested export E, net of independent generation. -/
def demand (A : Plant) (k : ℕ) (E : ℝ) : ℝ :=
  A.fixedLoad + k * A.stageLoad + E - A.other

/-- Electrical power available for the next cycle. Only the admitted spectrum
enters the direct converter. The full incident spectrum enters the energy budget. -/
def heaterCycle (A : Plant) (k : ℕ) (s : Finset ℝ) (J E x : ℝ) : ℝ :=
  max 0 (plantNet A U (fun i => x * I i) k
    (strictPower U (fun i => min x (saturationDrive I J) * I i) s) - E)

/-- Reduction of the plant ledger to a saturated feedback map. The direct gain
uses the net margin because direct recovery also displaces thermal generation. -/
lemma heaterCycle_eq (A : Plant) (k : ℕ) (s : Finset ℝ) (J E : ℝ) :
    heaterCycle U I A k s J E = heaterStep (A.heat * sourceGain U I)
      (margin A * strictPower U I s) (saturationDrive I J) (demand A k E) := by
  funext x
  have h : ∑ i, U i * (x * I i) = x * sourceGain U I := by
    rw [sourceGain, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [heaterCycle, strictPower_scale_current, plantNet, h, heaterStep]
  unfold margin demand
  congr 1
  ring

/-!

## C. Passive sources

-/

/-- With nonnegative recirculation and net margin, a passive source cannot
achieve combined small-signal gain greater than one. -/
lemma passive_gain_le_one (A : Plant) (s : Finset ℝ)
    (hU : ∀ i, 0 ≤ U i) (hI : ∀ i, 0 ≤ I i) (hr : 0 ≤ A.recirculation)
    (hm : 0 ≤ margin A) (hg : sourceGain U I ≤ 1) :
    A.heat * sourceGain U I + margin A * strictPower U I s ≤ 1 := by
  have h₀ : 0 ≤ sourceGain U I := Finset.sum_nonneg fun i _ => mul_nonneg (hU i) (hI i)
  obtain ⟨t, _, ht⟩ := capacity_attained U I s.card
  have hp : strictPower U I s ≤ sourceGain U I :=
    (strictPower_le_capacity U I s.card hI le_rfl).trans
      (ht.trans_le (layout_le_incident U I hU hI t))
  have h := mul_le_mul_of_nonneg_left hp hm
  unfold margin at h ⊢
  linarith [mul_nonneg hr h₀]

end ClassicalMechanics.DirectConverter
