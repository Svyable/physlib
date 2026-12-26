/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!

# Ohmic dissipation of magnetic energy

An exact energy balance for the resistive part of a finite dimensional induction equation.

## i. Overview

In energy-normalized coordinates let `C` be a discrete curl, mapping magnetic
coefficients to currents. For a closed system the resistive field rate is minus
the transpose of this same operator applied to the resistive electric field.
This adjoint pairing accounts for the absence of boundary power. The curl need
not be square and each current may have its own time-dependent resistivity.

The magnetic energy loss is the sum of the individual Joule heating rates.
A zero resistivity leaves that current unconstrained at zero loss.

## ii. Key results

- `FluidDynamics.Ohmic.hasDerivAt_energy` gives the exact energy loss rate.
- `FluidDynamics.Ohmic.heating_eq_zero_iff` characterizes zero dissipation.
- `FluidDynamics.Ohmic.energy_le` proves decay over a finite interval.

## iii. Table of contents

- A. Curl and resistive induction
- B. Energy balance

## iv. References

* H. Goedbloed, R. Keppens and S. Poedts, Magnetohydrodynamics of Laboratory and
  Astrophysical Plasmas, for resistive magnetohydrodynamics. [ref: goedbloed_keppens_poedts_2019]
-/

@[expose] public noncomputable section

namespace FluidDynamics.Ohmic

open Set Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-!

## A. Curl and resistive induction

-/

/-- Current coefficients obtained by applying the discrete curl. -/
def current (C : κ → ι → ℝ) (B : ι → ℝ) (j : κ) : ℝ := ∑ i, C j i * B i

/-- Resistive part of the magnetic field rate with the adjoint curl. -/
def rate (C : κ → ι → ℝ) (η : κ → ℝ) (B : ι → ℝ) (i : ι) : ℝ :=
  -∑ j, C j i * (η j * current C B j)

/-- Magnetic energy in coordinates normalized by the energy inner product. -/
def energy (B : ι → ℝ) : ℝ := ∑ i, B i * B i / 2

/-- Total Joule heating in the current coefficients. -/
def heating (C : κ → ι → ℝ) (η : κ → ℝ) (B : ι → ℝ) : ℝ :=
  ∑ j, η j * current C B j ^ 2

/-!

## B. Energy balance

-/

/-- Discrete integration by parts gives the magnetic work of the resistive field. -/
lemma work_eq (C : κ → ι → ℝ) (η : κ → ℝ) (B : ι → ℝ) :
    ∑ i, B i * rate C η B i = -heating C η B := by
  simp only [rate, mul_neg, mul_sum, sum_neg_distrib, heating]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [show η j * current C B j ^ 2 = (η j * current C B j) * ∑ i, C j i * B i by
    rw [sq, ← mul_assoc]; rfl, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

/-- The resistive induction equation turns magnetic energy into Joule heat. -/
lemma hasDerivAt_energy (C : κ → ι → ℝ) (η : κ → ℝ) {B : ℝ → ι → ℝ} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun s => B s i) (rate C η (B t) i) t) :
    HasDerivAt (fun s => energy (B s)) (-heating C η (B t)) t := by
  rw [← work_eq]
  unfold energy
  refine HasDerivAt.fun_sum (A := fun i s => B s i * B s i / 2)
    (A' := fun i => B t i * rate C η (B t) i) fun i _ => ?_
  refine (((h i).mul (h i)).div_const 2).congr_deriv ?_
  ring

/-- Every channel with positive resistivity must carry zero current at zero loss. -/
lemma heating_eq_zero_iff (C : κ → ι → ℝ) {η : κ → ℝ} (hη : ∀ j, 0 ≤ η j) (B : ι → ℝ) :
    heating C η B = 0 ↔ ∀ j, η j = 0 ∨ current C B j = 0 := by
  unfold heating
  rw [sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hη j) (sq_nonneg _))]
  simp

/-- Nonnegative resistivities prevent any increase in magnetic energy. -/
lemma energy_le (C : κ → ι → ℝ) {η : ℝ → κ → ℝ} {B : ℝ → ι → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hη : ∀ t ∈ Ioo a b, ∀ j, 0 ≤ η t j)
    (h : ∀ t ∈ Icc a b, ∀ i, HasDerivAt (fun s => B s i) (rate C (η t) (B t) i) t) :
    energy (B b) ≤ energy (B a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hd (t : ℝ) (ht : t ∈ Icc a b) := hasDerivAt_energy C (η t) (B := B) (h t ht)
  obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope (fun t => energy (B t))
    (fun t => -heating C (η t) (B t)) hlt
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have hp : 0 ≤ heating C (η c) (B c) :=
    sum_nonneg fun j _ => mul_nonneg (hη c hc j) (sq_nonneg _)
  apply sub_nonpos.mp
  rw [← (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hs]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) (sub_nonneg.mpr hlt.le)

end FluidDynamics.Ohmic
