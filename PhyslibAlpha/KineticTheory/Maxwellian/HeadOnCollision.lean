/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.KineticTheory.Maxwellian.HeatExchange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Sharp energy transfer in a head-on collision

Reversing relative velocity maximizes energy transfer to a stationary target.

## i. Overview

A particle of mass a and velocity v strikes a stationary particle of mass b.
Specify an outgoing relative velocity w of the same length as v. The resulting
velocities conserve total momentum and energy. The loss in transfer compared
with a head-on collision is a positive multiple of the squared norm of v + w.
Thus reversal is the unique maximizing direction. A head-on collision transfers all
nonzero incident energy exactly when the two masses are equal.

A measure placing unit mass on an event and its reverse gives a concrete test
of the two-temperature heat exchange theorem. The stationary target is a
condition on one incoming event. Both species have Maxwellian populations with
zero drift. The discrete measure is a test kernel, not a physical collision rate.

## ii. Key results

- `scattering_conserves` proves energy conservation from the velocity law.
- `headOn_gap` gives the exact loss from a nonoptimal scattering direction.
- `headOn_complete_iff` characterizes complete energy transfer.
- `scattering_heat_pos_iff` characterizes strict net heat for the test kernel.

## iii. Table of contents

- A. Elastic scattering
- B. Head-on optimum
- C. Reversible test kernel

## iv. References

* B. Grec, Contributions to the modelling of multispecies or multiphasic fluid flows
  in asymptotic regimes, chapter 2, equations (2.3) and (2.4) on
  [binary collisions](https://helios2.mi.parisdescartes.fr/~bgrec/HDR-BGrec.pdf#page=18).
  [ref: grec_2025_mixtures]
-/

@[expose] public noncomputable section

namespace KineticTheory

open MeasureTheory VelocityDistribution

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Event" => (V × V) × (V × V)

variable {a b : ℝ} {v w : V}

/-!

## A. Elastic scattering

-/

/-- Outgoing velocities with incoming pair (v, 0) and final relative velocity w. -/
def scatteringPair (a b : ℝ) (v w : V) : V × V :=
  ((a / (a + b)) • v + (b / (a + b)) • w, (a / (a + b)) • (v - w))

lemma scattering_momentum (ha : 0 < a) (hb : 0 < b) (v w : V) :
    a • (scatteringPair a b v w).1 + b • (scatteringPair a b v w).2 = a • v := by
  simp only [scatteringPair, smul_add, smul_sub, smul_smul]
  rw [show a * (b / (a + b)) = b * (a / (a + b)) by ring,
    add_add_sub_cancel, ← add_smul, ← add_mul, mul_div_cancel₀ _ (by positivity : a + b ≠ 0)]

lemma scattering_relative (ha : 0 < a) (hb : 0 < b) (v w : V) :
    (scatteringPair a b v w).1 - (scatteringPair a b v w).2 = w := by
  simp only [scatteringPair, smul_sub]
  rw [sub_sub_eq_add_sub, add_assoc, ← add_smul, ← add_div, add_comm b a,
    div_self (by positivity : a + b ≠ 0), one_smul, add_sub_cancel_left]

lemma scattering_conserves (ha : 0 < a) (hb : 0 < b) (hw : ‖w‖ = ‖v‖) :
    ConservesPairEnergy a b 0 (v, 0) (scatteringPair a b v w) := by
  simp only [ConservesPairEnergy, velocityEnsemble_energy, scatteringPair, sub_zero, norm_zero,
    norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
    real_inner_smul_right, norm_sub_sq_real, hw]
  field_simp
  ring

lemma scattering_transfer (ha : 0 < a) (hb : 0 < b) (hw : ‖w‖ = ‖v‖) :
    energyTransfer a 0 (v, 0) (scatteringPair a b v w) =
      b / 2 * (a / (a + b)) ^ 2 * ‖v - w‖ ^ 2 := by
  rw [energyTransfer_eq_gain (scattering_conserves ha hb hw)]
  simp only [scatteringPair, velocityEnsemble_energy, sub_zero, norm_zero, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-!

## B. Head-on optimum

-/

/-- The squared velocity discrepancy from reversal gives an exact remainder term. -/
lemma headOn_gap (ha : 0 < a) (hb : 0 < b) (hw : ‖w‖ = ‖v‖) :
    energyTransfer a 0 (v, 0) (scatteringPair a b v (-v)) -
      energyTransfer a 0 (v, 0) (scatteringPair a b v w) =
        b / 2 * (a / (a + b)) ^ 2 * ‖v + w‖ ^ 2 := by
  rw [scattering_transfer ha hb (norm_neg v), scattering_transfer ha hb hw]
  have h : ‖v - -v‖ ^ 2 = ‖v - w‖ ^ 2 + ‖v + w‖ ^ 2 := by
    rw [sub_neg_eq_add, norm_add_sq_real, norm_sub_sq_real, norm_add_sq_real, hw,
      real_inner_self_eq_norm_sq]
    ring
  rw [h]
  ring

lemma headOn_maximal_iff (ha : 0 < a) (hb : 0 < b) (hw : ‖w‖ = ‖v‖) :
    energyTransfer a 0 (v, 0) (scatteringPair a b v (-v)) ≤
      energyTransfer a 0 (v, 0) (scatteringPair a b v w) ↔ w = -v := by
  constructor
  · intro h
    by_contra hn
    have hv : v + w ≠ 0 := fun hz => hn (eq_neg_of_add_eq_zero_left ((add_comm w v).trans hz))
    have hp : 0 < b / 2 * (a / (a + b)) ^ 2 * ‖v + w‖ ^ 2 :=
      mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr hv))
    linarith only [h, hp, headOn_gap ha hb hw]
  · rintro rfl
    exact le_rfl

lemma headOn_fraction (ha : 0 < a) (hb : 0 < b) (v : V) :
    energyTransfer a 0 (v, 0) (scatteringPair a b v (-v)) =
      (4 * a * b / (a + b) ^ 2) * (velocityEnsemble a 0).energy v := by
  rw [scattering_transfer ha hb (norm_neg v), sub_neg_eq_add, norm_add_sq_real,
    real_inner_self_eq_norm_sq, velocityEnsemble_energy, sub_zero]
  field_simp
  ring

lemma headOn_complete_iff (ha : 0 < a) (hb : 0 < b) (hv : v ≠ 0) :
    energyTransfer a 0 (v, 0) (scatteringPair a b v (-v)) =
      (velocityEnsemble a 0).energy v ↔ a = b := by
  have he : 0 < (velocityEnsemble a 0).energy v := by
    rw [velocityEnsemble_energy, sub_zero]
    exact mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr hv))
  rw [headOn_fraction ha hb, mul_eq_right₀ he.ne', div_eq_iff (by positivity)]
  constructor
  · intro h
    have hs : (a - b) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
  · rintro rfl
    ring

/-!

## C. Reversible test kernel

-/

/-- An encounter together with its reverse, each with unit measure. -/
def eventPair (p : Event) : Measure Event := Measure.dirac p + Measure.dirac p.swap

lemma eventPair_reversible (p : Event) :
    MeasurePreserving Prod.swap (eventPair p) (eventPair p) := by
  refine ⟨measurable_swap, ?_⟩
  rw [eventPair, Measure.map_add _ _ measurable_swap, Measure.map_dirac, Measure.map_dirac,
    Prod.swap_swap, add_comm]

lemma eventPair_ae (p : Event) (P : Event → Prop) :
    (∀ᵐ e ∂eventPair p, P e) ↔ P p ∧ P p.swap := by
  rw [eventPair, ae_add_measure_iff, ae_dirac_eq, ae_dirac_eq]
  rfl

/-- Forward scattering is the only direction that gives zero heat in this test
when the first population is hotter. -/
lemma scattering_heat_pos_iff (ha : 0 < a) (hb : 0 < b) (hw : ‖w‖ = ‖v‖)
    {T S : Temperature} {n m : ℝ} (kB : BoltzmannConstant)
    (hT : 0 < (T : ℝ)) (hS : 0 < (S : ℝ)) (hst : (S : ℝ) < T)
    (hn : 0 < n) (hm : 0 < m) :
    0 < (∫ p, directedHeat a 0 (maxwellian a kB T n 0) (maxwellian b kB S m 0) p
      ∂eventPair ((v, 0), scatteringPair a b v w)) ↔ v ≠ w := by
  let p : Event := ((v, 0), scatteringPair a b v w)
  have hc : ∀ᵐ e ∂eventPair p, ConservesPairEnergy a b 0 e.1 e.2 := by
    rw [eventPair_ae]
    exact ⟨scattering_conserves ha hb hw, Eq.symm (scattering_conserves ha hb hw)⟩
  have hi : Integrable (directedHeat a 0 (maxwellian a kB T n 0) (maxwellian b kB S m 0))
      (eventPair p) := by
    rw [eventPair, integrable_add_measure]
    exact ⟨integrable_dirac (by simp), integrable_dirac (by simp)⟩
  rw [heatExchange_pos_iff ha hb hT hS hn hm hst (eventPair_reversible p) hc hi, eventPair_ae]
  constructor
  · intro h hv
    have hz : energyTransfer a 0 p.1 p.2 = 0 := by
      rw [show energyTransfer a 0 p.1 p.2 =
        b / 2 * (a / (a + b)) ^ 2 * ‖v - w‖ ^ 2 from scattering_transfer ha hb hw]
      simp [hv]
    exact h ⟨hz, (energyTransfer_reverse a 0 p.1 p.2).trans (by rw [hz, neg_zero])⟩
  · intro hv h
    have hp : 0 < energyTransfer a 0 (v, 0) (scatteringPair a b v w) := by
      rw [scattering_transfer ha hb hw]
      exact mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hv)))
    exact hp.ne' h.1

end KineticTheory
