/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.KineticTheory.Maxwellian.VelocityEnsemble
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Detailed balance for two Maxwellians

The energy exchanged in an elastic collision determines its forward to reverse weight ratio.

## i. Overview

Consider two species with a common drift velocity and possibly different temperatures.
Each velocity pair has the product of the two Maxwellian densities as its weight. In
the common moving frame the sum of the two particle energies is conserved. The
incoming weight is the outgoing weight times the exponential of the energy lost by
the first species multiplied by the difference of inverse temperatures.

The paired contribution to heat transfer admits a lower bound using the smaller
weight and the square of the energy exchanged. In particular no cancellation between
different reversible pairs is needed to determine the sign. The argument applies
to any masses and positive temperatures and does not specify a scattering law.

## ii. Key results

- `maxwellian_pair_balance` relates the two weights without dividing by a density.
- `paired_heat_bound` gives a quantitative lower bound for one reversible pair.

## iii. Table of contents

- A. Energy transfer
- B. Maxwellian weights
- C. Heat transfer bound

## iv. References

* B. Grec, Contributions to the modelling of multispecies or multiphasic fluid flows
  in asymptotic regimes, chapter 2, equations (2.3) and (2.4) on
  [binary collisions](https://helios2.mi.parisdescartes.fr/~bgrec/HDR-BGrec.pdf#page=18).
  [ref: grec_2025_mixtures]
* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition,
  section 5.1, equation (5.1.13), for the drifting Maxwellian.
  [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public noncomputable section

namespace KineticTheory

open Real VelocityDistribution

local notation "V" => EuclideanSpace ℝ (Fin 3)

variable {a b : ℝ} {kB : BoltzmannConstant} {T S : Temperature} {u : V}
  {x y : V × V}

/-!

## A. Energy transfer

-/

/-- Energy lost by the first particle, measured relative to the common drift. -/
def energyTransfer (a : ℝ) (u : V) (x y : V × V) : ℝ :=
  (velocityEnsemble a u).energy x.1 - (velocityEnsemble a u).energy y.1

/-- Equality of the two total kinetic energies in the moving frame. -/
def ConservesPairEnergy (a b : ℝ) (u : V) (x y : V × V) : Prop :=
  (velocityEnsemble a u).energy x.1 + (velocityEnsemble b u).energy x.2 =
    (velocityEnsemble a u).energy y.1 + (velocityEnsemble b u).energy y.2

lemma energyTransfer_reverse (a : ℝ) (u : V) (x y : V × V) :
    energyTransfer a u y x = -energyTransfer a u x y := by
  exact (neg_sub _ _).symm

lemma energyTransfer_eq_gain (h : ConservesPairEnergy a b u x y) :
    energyTransfer a u x y =
      (velocityEnsemble b u).energy y.2 - (velocityEnsemble b u).energy x.2 := by
  unfold energyTransfer
  unfold ConservesPairEnergy at h
  linarith

/-!

## B. Maxwellian weights

-/

/-- The normalization cancels between any two velocities of the same species. -/
lemma maxwellian_reweight (ha : 0 < a) (kB : BoltzmannConstant) (hT : 0 < (T : ℝ))
    (n : ℝ) (u v w : V) :
    maxwellian a kB T n u v = maxwellian a kB T n u w *
      exp ((T.β kB : ℝ) * ((velocityEnsemble a u).energy w -
        (velocityEnsemble a u).energy v)) := by
  have h (z : V) : -(‖z - u‖ ^ 2 / thermalSpeed a kB T ^ 2) =
      -(T.β kB : ℝ) * (velocityEnsemble a u).energy z := by
    rw [velocityEnsemble_energy, neg_mul, ← mul_assoc, β_mul_mass_div_two ha kB hT]
    ring
  rw [maxwellian_apply, maxwellian_apply, mul_assoc, ← exp_add, h v, h w]
  congr 2
  ring

/-- Product density for an independent velocity pair. -/
def pairWeight (f g : VelocityDistribution) (x : V × V) : ℝ := f x.1 * g x.2

/-- Detailed balance in terms of the energy lost by the first species. -/
lemma maxwellian_pair_balance (ha : 0 < a) (hb : 0 < b) (kB : BoltzmannConstant)
    (hT : 0 < (T : ℝ)) (hS : 0 < (S : ℝ)) (n m : ℝ) (h : ConservesPairEnergy a b u x y) :
    pairWeight (maxwellian a kB T n u) (maxwellian b kB S m u) x =
      pairWeight (maxwellian a kB T n u) (maxwellian b kB S m u) y *
        exp (((S.β kB : ℝ) - T.β kB) * energyTransfer a u x y) := by
  unfold pairWeight
  rw [maxwellian_reweight ha kB hT n u x.1 y.1, maxwellian_reweight hb kB hS m u x.2 y.2,
    mul_mul_mul_comm, ← exp_add, ← energyTransfer_eq_gain h]
  unfold energyTransfer
  congr 2
  ring

/-!

## C. Heat transfer bound

-/

lemma inverseTemperature_gap_pos (kB : BoltzmannConstant) (hS : 0 < (S : ℝ))
    (hst : (S : ℝ) < T) : 0 < (S.β kB : ℝ) - T.β kB := by
  rw [Temperature.β_toReal, Temperature.β_toReal]
  exact sub_pos.mpr (one_div_lt_one_div_of_lt (mul_pos kB.val_pos hS)
    (mul_lt_mul_of_pos_left hst kB.val_pos))

/-- A forward weight A and reverse weight B obeying detailed balance give at
least this much paired heat when the inverse temperature gap d is nonnegative.
The bound applies to energy transfers q of either sign. -/
lemma paired_heat_bound {A B d q : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ d)
    (h : A = B * exp (d * q)) :
    d * q ^ 2 * min A B ≤ q * (A - B) := by
  have hl := mul_le_mul_of_nonneg_left (min_le_right A B) (mul_nonneg hd (sq_nonneg q))
  have hr := mul_le_mul_of_nonneg_left (min_le_left A B) (mul_nonneg hd (sq_nonneg q))
  rcases le_total 0 q with hq | hq
  · have he := mul_le_mul_of_nonneg_left (add_one_le_exp (d * q)) hb
    rw [← h] at he
    linarith only [hl, mul_le_mul_of_nonneg_left he hq]
  · have h' : B = A * exp (-(d * q)) := by
      rw [h, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    have he := mul_le_mul_of_nonneg_left (add_one_le_exp (-(d * q))) ha
    rw [← h'] at he
    linarith only [hr, mul_le_mul_of_nonpos_left he hq]

end KineticTheory
