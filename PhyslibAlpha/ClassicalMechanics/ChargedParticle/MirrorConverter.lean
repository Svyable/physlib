/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.DirectConverter
public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.MagneticMirror
import Mathlib.Tactic.Ring

/-!

# Direct conversion after a magnetic mirror

The peak field determines the incident current and the exit field determines its energy.

## i. Overview

Consider a finite spectrum of positive ions of one species. The magnetic moment is fixed
along a prescribed field line with constant electric potential up to the exit. An ideal
filter passes exactly those groups without a first zero of parallel kinetic energy.
This is a selection rule and does not assert a time of flight. A separate retarding
stage acts on the longitudinal energy remaining at the exit.

The peak field can occur strictly before the exit. Substituting the exit field for the
peak in the transmission test could count an ion that encounters an earlier barrier.
The resulting finite load test also excludes a group at the mirror threshold.

## ii. Key results

- `mirrorCurrent_eq` eliminates the spatial first-zero test from the transmitted current.
- `exists_positive_mirror_net_iff` tests the entire spectrum at finitely many thresholds.
- `mirror_power_balance` accounts separately for blocked and perpendicular power.

## iii. Table of contents

- A. Transmission through the mirror
- B. Power at the collector

## iv. References

* R. Fitzpatrick, Magnetic Mirrors. [ref: fitzpatrick_magnetic_mirrors]
* W. L. Barr and R. W. Moir, Test Results on Plasma Direct Converters. [ref: barr_moir_1983]
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.ChargedParticle

open Set DirectConverter

variable {ι : Type*} (S : ChargedParticle) (T μ I : ι → ℝ)

/-!

## A. Transmission through the mirror

-/

open scoped Classical in
/-- Current admitted by the no-zero rule at zero reference potential. -/
def mirrorCurrent (B : ℝ → ℝ) (a b : ℝ) (i : ι) : ℝ :=
  if ∃ x ∈ Ioc a b, S.mirrorPotential (μ i) B (fun _ => 0) x = T i ∧
      ∀ y ∈ Ico a x, S.mirrorPotential (μ i) B (fun _ => 0) y < T i then 0 else I i

/-- The transmitted spectrum computed from the peak field alone. -/
def peakCurrent (peak : ℝ) (i : ι) : ℝ := if μ i * peak < T i then I i else 0

/-- A group exactly on the loss cone boundary is excluded, even at an interior peak. -/
lemma mirrorCurrent_eq {B : ℝ → ℝ} {a b p : ℝ}
    (hB : ContinuousOn B (Icc a b)) (hμ : ∀ i, 0 ≤ μ i) (hT : ∀ i, μ i * B a < T i)
    (hp : p ∈ Icc a b) (hmax : IsMaxOn B (Icc a b) p) :
    S.mirrorCurrent T μ I B a b = peakCurrent T μ I (B p) := by
  funext i
  have ha : S.mirrorPotential (μ i) B (fun _ => 0) a < T i := by
    simpa [mirrorPotential] using hT i
  have hpeak : (∃ z ∈ Icc a b, T i ≤ S.mirrorPotential (μ i) B (fun _ => 0) z) ↔
      T i ≤ μ i * B p := by
    simp only [mirrorPotential, mul_zero, add_zero]
    constructor
    · rintro ⟨z, hz, h⟩
      exact h.trans (mul_le_mul_of_nonneg_left (hmax hz) (hμ i))
    · exact fun h => ⟨p, hp, h⟩
  have h := (S.firstMirrorPoint_iff hB continuousOn_const ha).trans hpeak
  unfold mirrorCurrent peakCurrent
  split
  · rename_i hit
    simp [not_lt.mpr (h.mp hit)]
  · rename_i miss
    simp [lt_of_not_ge (mt h.mpr miss)]

/-!

## B. Power at the collector

-/

/-- Longitudinal kinetic energy per unit charge for transmitted groups.
The value on blocked groups is immaterial since their transmitted current is zero. -/
def exitVoltage (exitField : ℝ) (i : ι) : ℝ := (T i - μ i * exitField) / S.charge

/-- For positive ions the voltage threshold is precisely a longitudinal energy test. -/
lemma lt_exitVoltage_iff (hq : 0 < S.charge) (V B : ℝ) (i : ι) :
    V < S.exitVoltage T μ B i ↔ μ i * B + S.charge * V < T i := by
  rw [exitVoltage, lt_div_iff₀ hq, mul_comm V, lt_sub_iff_add_lt', add_comm]

variable [Fintype ι]

/-- A continuous field profile and a continuous voltage search reduce to a finite
test using the peak field for transmission and the exit field for deceleration. -/
lemma exists_positive_mirror_net_iff {B : ℝ → ℝ} {a b p L : ℝ}
    (hB : ContinuousOn B (Icc a b)) (hμ : ∀ i, 0 ≤ μ i) (hT : ∀ i, μ i * B a < T i)
    (hp : p ∈ Icc a b) (hmax : IsMaxOn B (Icc a b) p) (hI : ∀ i, 0 ≤ I i)
    (hL : 0 ≤ L) :
    (∃ V : ℝ, 0 ≤ V ∧
      0 < power (S.exitVoltage T μ (B b)) (S.mirrorCurrent T μ I B a b) V - L) ↔
    ∃ i, L < S.exitVoltage T μ (B b) i *
      tailCurrent (S.exitVoltage T μ (B b)) (peakCurrent T μ I (B p))
        (S.exitVoltage T μ (B b) i) := by
  rw [S.mirrorCurrent_eq T μ I hB hμ hT hp hmax]
  apply exists_positive_net_iff _ _ _ hL
  intro i
  unfold peakCurrent
  split <;> simp [hI]

/-- With J the transmitted current, the incident kinetic power splits into electrical
output, residual and rejected longitudinal power, perpendicular power and blocked power. -/
lemma mirror_power_balance (J : ι → ℝ) (B V : ℝ) :
    power (S.exitVoltage T μ B) J V + residual (S.exitVoltage T μ B) J V +
      rejected (S.exitVoltage T μ B) J V + (∑ i, μ i * B / S.charge * J i) +
      (∑ i, T i / S.charge * (I i - J i)) = ∑ i, T i / S.charge * I i := by
  rw [power_balance, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold exitVoltage
  ring

/-- Even before subtracting operating loads, the collector cannot deliver more
than the original kinetic power. This needs no continuity or peak assumption. -/
lemma mirror_power_le_incident (B : ℝ → ℝ) (a b V : ℝ) (hq : 0 < S.charge)
    (hB : 0 ≤ B b) (hμ : ∀ i, 0 ≤ μ i) (hT : ∀ i, 0 ≤ T i) (hI : ∀ i, 0 ≤ I i) :
    power (S.exitVoltage T μ (B b)) (S.mirrorCurrent T μ I B a b) V ≤
      ∑ i, T i / S.charge * I i := by
  unfold power
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hn := mul_nonneg (div_nonneg (hT i) hq.le) (hI i)
  split
  · rename_i h
    have hv : V ≤ T i / S.charge :=
      h.le.trans (div_le_div_of_nonneg_right (sub_le_self _ (mul_nonneg (hμ i) hB)) hq.le)
    unfold mirrorCurrent
    split
    · simpa only [mul_zero] using hn
    · exact mul_le_mul_of_nonneg_right hv (hI i)
  · simpa only [mul_zero] using hn

end ClassicalMechanics.ChargedParticle
