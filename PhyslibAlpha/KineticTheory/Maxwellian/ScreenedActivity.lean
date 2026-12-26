/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.KineticTheory.Maxwellian.CoulombExchange
public import PhyslibAlpha.KineticTheory.Maxwellian.HeatExchange
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Exchange activity in screened elastic scattering

Relate the detailed-balance second moment to the screened angular kernel.

## i. Overview

The activity in HeatExchange is a squared transfer weighted by the smaller
of the forward and reverse populations. Reduce its differential integrand
to the incoming weight. Azimuth is uniform, with outgoing relative velocity
w specified at each angle. Relative speeds are in the same units as the
velocities in the pair distribution. Subtract the common drift throughout.
The bound uses the squared half-angle sine s and holds at every azimuth.

## ii. Key results

- `screened_activity_eq` reduces the differential second moment by detailed balance.
- `integrated_activity_bound` bounds the angular integral by the transport logarithm.

## iii. Table of contents

- A. Elastic pairs
- B. Screened second moment

## iv. References

* Geant4 Collaboration, Physics Reference Manual, Single Scattering, Screened
  Coulomb Potential and NIEL, equations (72) to (75), for the angular law.
  [ref: geant4_screened_coulomb]
-/

@[expose] public noncomputable section

namespace KineticTheory

open Real MeasureTheory Set VelocityDistribution

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-!

## A. Elastic pairs

-/

/-- Pair velocities in the common drift frame. -/
def pairVelocities (a b : ℝ) (c v : V) : V × V :=
  (c + (b / (a + b)) • v, c - (a / (a + b)) • v)

lemma elastic_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c v w : V) (hw : ‖w‖ = ‖v‖) :
    ConservesPairEnergy a b 0 (pairVelocities a b c v) (pairVelocities a b c w) := by
  simp only [ConservesPairEnergy, pairVelocities, velocityEnsemble_energy, sub_zero,
    norm_add_sq_real, norm_sub_sq_real, norm_smul, hw, real_inner_smul_right]
  field_simp
  ring

/-- Energy lost by the first species equals a centre of mass projection. -/
lemma pair_energy_loss (a b : ℝ) (c v w : V) (hw : ‖w‖ = ‖v‖) :
    energyTransfer a 0 (pairVelocities a b c v) (pairVelocities a b c w) =
      pairMass a b * inner ℝ c (v - w) := by
  rw [← collision_loss_eq _ _ _ _ _ hw]
  simp only [energyTransfer, pairVelocities, velocityEnsemble_energy, sub_zero,
    collisionLoss, mul_sub]

/-!

## B. Screened second moment

-/

/-- Flux times differential cross section times exchange activity
per unit squared half-angle sine, with normalized azimuthal measure. -/
def screenedActivity (K A s a b : ℝ) (f g : VelocityDistribution) (c v w : V) : ℝ :=
  4 * π * ‖v‖ * screenedSection K (pairMass a b) ‖v‖ A s *
    exchangeActivity a 0 f g (pairVelocities a b c v, pairVelocities a b c w)

lemma screened_activity_eq (K A s : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (kB : BoltzmannConstant) {T S : Temperature} (ht : 0 < (T : ℝ)) (hs : 0 < (S : ℝ))
    {n m : ℝ} (hn : 0 < n) (hm : 0 < m) (c v w : V) (hw : ‖w‖ = ‖v‖) :
    let f := maxwellian a kB T n 0
    let g := maxwellian b kB S m 0
    let q := pairMass a b * inner ℝ c (v - w)
    screenedActivity K A s a b f g c v w =
      4 * π * ‖v‖ * screenedSection K (pairMass a b) ‖v‖ A s *
        (q ^ 2 * (pairWeight f g (pairVelocities a b c v) *
          min 1 (exp (-(((S.β kB : ℝ) - T.β kB) * q))))) := by
  have he := maxwellian_pair_balance ha hb kB ht hs n m (elastic_pair ha hb c v w hw)
  have hq := pair_energy_loss a b c v w hw
  rw [hq] at he
  have hp := maxwellian_pairWeight_pos (u := (0 : V)) (kB := kB) ha hb ht hs hn hm
    (pairVelocities a b c v)
  simp only [screenedActivity, exchangeActivity, hq, mul_min_of_nonneg _ _ hp.le, mul_one]
  rw [he, mul_assoc _ (exp _) (exp _), ← exp_add, add_neg_cancel, exp_zero, mul_one]

/-- Angular bound on the actual squared moment. It holds for every choice
of outgoing azimuth as a function of s, so also for its azimuthal average. -/
lemma integrated_activity_bound (K : ℝ) {A a b : ℝ} (hA : 0 < A)
    (f g : VelocityDistribution) (c v : V) (w : ℝ → V)
    (hp : 0 ≤ pairWeight f g (pairVelocities a b c v))
    (hw : ∀ s ∈ Icc (0 : ℝ) 1, ‖w s‖ = ‖v‖)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, ‖v - w s‖ ^ 2 = 4 * s * ‖v‖ ^ 2)
    (hi : IntervalIntegrable (fun s => screenedActivity K A s a b f g c v (w s)) volume 0 1) :
    (∫ s in (0 : ℝ)..1, screenedActivity K A s a b f g c v (w s)) ≤
      (2 * pairMass a b ^ 2 * ‖c‖ ^ 2 * ‖v‖ ^ 3 * pairWeight f g (pairVelocities a b c v)) *
        (4 * π * K ^ 2 / (pairMass a b ^ 2 * ‖v‖ ^ 4) * transportLog A) := by
  rw [← screened_transport _ _ _ hA, screenedTransport, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one hi
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    have h₁ : ContinuousOn (fun s : ℝ => 4 * π * (2 * s)) (Icc 0 1) := by fun_prop
    have h₂ : ContinuousOn (fun s : ℝ => (A + s) ^ 2) (Icc 0 1) := by fun_prop
    have h₃ : ContinuousOn (fun s => screenedSection K (pairMass a b) ‖v‖ A s)
        (Icc 0 1) := by
      unfold screenedSection
      exact continuousOn_const.div h₂ (fun s hs => by
        have : 0 ≤ s := hs.1
        exact pow_ne_zero 2 (add_pos_of_pos_of_nonneg hA this).ne')
    exact continuousOn_const.mul (h₁.mul h₃)
  intro s hs
  have hq := pair_energy_loss a b c v (w s) (hw s hs)
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm c (v - w s)) 2
  rw [sq_abs, mul_pow, hd s hs] at h
  have hk : 0 ≤ screenedSection K (pairMass a b) ‖v‖ A s := by unfold screenedSection; positivity
  simp only [screenedActivity, exchangeActivity, hq, mul_pow]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (min_le_left _ _) (by positivity)) (by positivity)) ?_
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (sq_nonneg (pairMass a b))) hp) (by positivity)) ?_
  exact le_of_eq (by ring)

end KineticTheory
