/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.FluidDynamics.ResistiveFlux
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith

/-!

# Magnetic helicity under resistive induction

The cost of changing helicity follows from a moving flux measurement.

## i. Overview

Take a symmetric discrete curl C and a vector potential A in temporal gauge.
Its evolution is minus resistivity times current. The magnetic field is C A.
Symmetry implements the boundary condition needed for integration by parts.
The helicity pairing is insensitive to the kernel of C. Its change gives a
global constraint on relaxation, without classifying individual field lines.

## ii. Key results

- `FluidDynamics.Ohmic.gauge` proves independence of the choice of potential.
- `FluidDynamics.Ohmic.helicity_rate` gives the resistive helicity law.
- `FluidDynamics.Ohmic.helicity_cost` controls the change by the energy lost.

## iii. Table of contents

- A. Potential and field
- B. Dissipation bound

## iv. References

* H. Goedbloed, R. Keppens and S. Poedts, Magnetohydrodynamics of Laboratory and
  Astrophysical Plasmas. [ref: goedbloed_keppens_poedts_2019]
-/

@[expose] public noncomputable section

namespace FluidDynamics.Ohmic

open Set Finset

variable {ι : Type*} [Fintype ι] {C : ι → ι → ℝ}

/-!

## A. Potential and field

-/

/-- Pairing of the potential with its curl. -/
def helicity (C : ι → ι → ℝ) (A : ι → ℝ) : ℝ := measuredFlux A (current C A)

private lemma exchange (hs : ∀ i j, C i j = C j i) (A D : ι → ℝ) :
    measuredFlux A (current C D) = measuredFlux D (current C A) := by
  simp only [measuredFlux, current, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [hs i j]
  ring

/-- Potentials giving the same magnetic field have equal helicity. -/
lemma gauge (hs : ∀ i j, C i j = C j i) {A D : ι → ℝ} (h : current C A = current C D) :
    helicity C A = helicity C D := by
  unfold helicity
  rw [h, exchange hs A D, h]

/-- Resistive evolution of a vector potential in temporal gauge. -/
def Potential (C : ι → ι → ℝ) (η : ι → ℝ) (A : ℝ → ι → ℝ) (t : ℝ) : Prop :=
  ∀ i, HasDerivAt (fun s => A s i) (-(η i * current C (current C (A t)) i)) t

variable {A : ℝ → ι → ℝ} {t : ℝ} {η : ι → ℝ}

/-- Taking the curl recovers the magnetic induction equation. -/
lemma induction (hs : ∀ i j, C i j = C j i) (h : Potential C η A t) (i : ι) :
    HasDerivAt (fun s => current C (A s) i) (rate C η (current C (A t)) i) t := by
  have hd := HasDerivAt.fun_sum (u := univ) (A := fun j s => C i j * A s j)
    (A' := fun j => C i j * -(η j * current C (current C (A t)) j))
    (fun j _ => (h j).const_mul (C i j))
  refine hd.congr_deriv ?_
  simp only [rate, mul_neg, sum_neg_distrib]
  congr 1
  exact sum_congr rfl fun j _ => by rw [hs i j]

/-- Both factors of the pairing contribute the same resistive voltage. -/
lemma helicity_rate (hs : ∀ i j, C i j = C j i) (h : Potential C η A t) :
    HasDerivAt (fun s => helicity C (A s))
      (2 * -voltage C η (A t) (current C (A t))) t := by
  let B := current C (A t)
  have hd := HasDerivAt.fun_sum (u := univ) (A := fun i s => A s i * current C (A s) i)
    (A' := fun i => -(η i * current C B i) * B i + A t i * rate C η B i)
    (fun i _ => (h i).mul (induction hs h i))
  have hv := hasDerivAt_measuredFlux C η (A t) (B := fun s => current C (A s))
    (induction hs h)
  have hw := HasDerivAt.fun_sum (u := univ) (A := fun i s => A t i * current C (A s) i)
    (A' := fun i => A t i * rate C η B i) (fun i _ => (induction hs h i).const_mul _)
  refine hd.congr_deriv ?_
  rw [sum_add_distrib, hw.unique hv, two_mul]
  congr 1
  rw [voltage, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by unfold B; ring

/-!

## B. Dissipation bound

-/

private lemma test_bound {R : ℝ} (h : ∀ i, η i ≤ R) (D : ι → ℝ) :
    heating C η D ≤ 2 * R * energy (current C D) := by
  unfold heating energy
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  nlinarith only [mul_le_mul_of_nonneg_right (h i) (sq_nonneg (current C D i))]

/-- A prescribed helicity change forces energy loss even when curl has a kernel. -/
lemma helicity_cost (hs : ∀ i j, C i j = C j i) {a b R : ℝ} {e : ℝ → ι → ℝ}
    (hab : a ≤ b) (hr : 0 ≤ R) (he : ∀ s ∈ Ioo a b, ∀ i, e s i ∈ Icc 0 R)
    (h : ∀ s ∈ Icc a b, Potential C (e s) A s) :
    let B := fun s => current C (A s)
    (helicity C (A b) - helicity C (A a)) ^ 2 ≤
      8 * R * energy (B a) * (b - a) * (energy (B a) - energy (B b)) := by
  intro B
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have bound (z : ℝ) : 0 ≤ 2 * R * energy (B a) * (b - a) * (z * z) +
      (-(helicity C (A b) - helicity C (A a))) * z + (energy (B a) - energy (B b)) := by
    let g (s : ℝ) := energy (B s) + z * helicity C (A s)
    let f (s : ℝ) := -heating C (e s) (B s) + z * (2 * -voltage C (e s) (A s) (B s))
    have hd (s : ℝ) (ht : s ∈ Icc a b) : HasDerivAt g (f s) s :=
      (hasDerivAt_energy C (e s) (B := B) (induction hs (h s ht))).add
        ((helicity_rate hs (h s ht)).const_mul z)
    obtain ⟨c, hc, hl⟩ := exists_hasDerivAt_eq_slope g f hlt
      (fun s ht => (hd s ht).continuousAt.continuousWithinAt)
      (fun s ht => hd s (Ioo_subset_Icc_self ht))
    have hen : energy (B c) ≤ energy (B a) :=
      energy_le C (η := e) hc.1.le (fun s ht i => (he s ⟨ht.1, ht.2.trans hc.2⟩ i).1)
        (fun s ht => induction hs (h s ⟨ht.1, ht.2.trans hc.2.le⟩))
    have hu : f c ≤ z ^ 2 * (2 * R * energy (B a)) := by
      unfold f
      rw [← mul_assoc, mul_comm z 2]
      exact (voltage_le C (fun i => (he c hc i).1) (A c) (B c) z).trans
        (mul_le_mul_of_nonneg_left ((test_bound (C := C) (fun i => (he c hc i).2)
          (A c)).trans (mul_le_mul_of_nonneg_left hen (by positivity))) (sq_nonneg _))
    rw [hl, div_le_iff₀ (sub_pos.mpr hlt)] at hu
    unfold g at hu
    linarith only [hu]
  have hd := discrim_le_zero bound
  unfold discrim at hd
  nlinarith only [hd]

end FluidDynamics.Ohmic
