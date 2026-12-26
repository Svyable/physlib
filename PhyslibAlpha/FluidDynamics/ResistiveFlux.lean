/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.FluidDynamics.OhmicDissipation
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith

/-!

# Resistive flux loss and magnetic energy

A finite time bound on the change of any linear flux measurement during Ohmic decay.

## i. Overview

In the energy coordinates of the discrete curl model, a fixed weight vector `A`
represents a flux measurement. Its discrete curl weights the resistive electric
field in the flux rate. For a discrete surface this represents its oriented boundary.
The heating of the test vector is the resistance factor for that measurement.

Completing a square at every time and applying the mean value theorem gives a bound
even when some resistivities vanish. The result controls flux change. Field line
connectivity and the ideal advection term are outside this discrete model.

## ii. Key results

- `FluidDynamics.Ohmic.hasDerivAt_measuredFlux` gives the signed flux rate.
- `FluidDynamics.Ohmic.flux_change_sq_le` bounds flux change by the magnetic energy drop.

## iii. Table of contents

- A. The boundary pairing
- B. Finite time loss

## iv. References

* H. Goedbloed, R. Keppens and S. Poedts, Magnetohydrodynamics of Laboratory and
  Astrophysical Plasmas, for the induction law. [ref: goedbloed_keppens_poedts_2019]
-/

@[expose] public noncomputable section

namespace FluidDynamics.Ohmic

open Set Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-!

## A. The boundary pairing

-/

/-- Magnetic flux sampled by the fixed weights `A`. -/
def measuredFlux (A B : ι → ℝ) : ℝ := ∑ i, A i * B i

/-- Resistive voltage paired with the curl of the measurement weights. -/
def voltage (C : κ → ι → ℝ) (η : κ → ℝ) (A B : ι → ℝ) : ℝ :=
  ∑ j, current C A j * (η j * current C B j)

/-- The rate of flux is minus the measured voltage. -/
lemma hasDerivAt_measuredFlux (C : κ → ι → ℝ) (η : κ → ℝ) (A : ι → ℝ)
    {B : ℝ → ι → ℝ} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun s => B s i) (rate C η (B t) i) t) :
    HasDerivAt (fun s => measuredFlux A (B s)) (-voltage C η A (B t)) t := by
  have hd := HasDerivAt.fun_sum (u := univ) (A := fun i s => A i * B s i)
    (A' := fun i => A i * rate C η (B t) i) (fun i _ => (h i).const_mul (A i))
  refine hd.congr_deriv ?_
  simp only [rate, mul_neg, mul_sum, sum_neg_distrib, voltage]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  unfold current
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  ring

/-- A square completion couples the field energy rate and the flux rate. -/
lemma voltage_le (C : κ → ι → ℝ) {η : κ → ℝ} (hη : ∀ j, 0 ≤ η j) (A B : ι → ℝ) (z : ℝ) :
    -heating C η B + 2 * z * (-voltage C η A B) ≤ z ^ 2 * heating C η A := by
  simp only [heating, voltage, mul_neg, mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  nlinarith only [mul_nonneg (hη j) (sq_nonneg (current C B j + z * current C A j))]

/-!

## B. Finite time loss

-/

/-- The squared flux change costs magnetic energy, with a factor given by elapsed
time times a uniform upper bound on the heating of the test vector. -/
lemma flux_change_sq_le (C : κ → ι → ℝ) (A : ι → ℝ)
    {η : ℝ → κ → ℝ} {B : ℝ → ι → ℝ} {a b R : ℝ} (hab : a ≤ b)
    (hη : ∀ t ∈ Ioo a b, ∀ j, 0 ≤ η t j)
    (hr : ∀ t ∈ Ioo a b, heating C (η t) A ≤ R)
    (h : ∀ t ∈ Icc a b, ∀ i, HasDerivAt (fun s => B s i) (rate C (η t) (B t) i) t) :
    (measuredFlux A (B b) - measuredFlux A (B a)) ^ 2 ≤
      R * (b - a) * (energy (B a) - energy (B b)) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have bound (z : ℝ) : 0 ≤ R * (b - a) * (z * z) +
      (-2 * (measuredFlux A (B b) - measuredFlux A (B a))) * z +
      (energy (B a) - energy (B b)) := by
    let g (s : ℝ) := energy (B s) + 2 * z * measuredFlux A (B s)
    let f (s : ℝ) := -heating C (η s) (B s) + 2 * z * (-voltage C (η s) A (B s))
    have hd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt g (f t) t :=
      (hasDerivAt_energy C (η t) (B := B) (h t ht)).add
        ((hasDerivAt_measuredFlux C (η t) A (B := B) (h t ht)).const_mul (2 * z))
    obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope g f hlt
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => hd t (Ioo_subset_Icc_self ht))
    have hu : f c ≤ z ^ 2 * R := (voltage_le C (hη c hc) A (B c) z).trans
      (mul_le_mul_of_nonneg_left (hr c hc) (sq_nonneg _))
    rw [hs, div_le_iff₀ (sub_pos.mpr hlt)] at hu
    unfold g at hu
    linarith only [hu]
  have hd := discrim_le_zero bound
  unfold discrim at hd
  nlinarith only [hd]

end FluidDynamics.Ohmic
