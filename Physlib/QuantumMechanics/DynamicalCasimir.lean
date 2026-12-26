/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Tactic.Linarith
public import Physlib.QuantumMechanics.PlanckConstant

/-!
# Dynamical Casimir energy budget

A finite set of cavity modes undergoes a linear change of annihilation operators.

## i. Overview

Only operator actions on the normalized incoming vacuum are needed. The incoming annihilators
kill it and the creation operators give orthonormal one-photon vectors. The outgoing
annihilator acts on that same vacuum by a Bogoliubov expansion. Its squared norm is the
expected outgoing occupation. No assumption about phases or diagonality is needed.

The coefficients are inputs. We do not derive them from a boundary trajectory or claim that
arbitrary arrays preserve the commutation relations. We assume a first law for the drive,
field and loss channel. All mode sums are finite and no continuum regularization is used.

## ii. Key results

- `occupation_eq` derives the photon count from orthonormality.
- `drive_eq` separates the vacuum shift, created radiation and losses.
- `cyclic_drive_eq_loss_iff` characterizes vanishing photon production.

## iii. Table of contents

- A. Mode mixing on the incoming vacuum
- B. Energy of the outgoing field

## iv. References

- None.
-/

@[expose] public section

namespace QuantumMechanics.DynamicalCasimir

open Constants

noncomputable section

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-!
## A. Mode mixing on the incoming vacuum
-/

/-- The three vector families are actions of the incoming annihilation, incoming creation
and outgoing annihilation operators on the same vacuum, respectively. -/
structure VacuumMixing (ι H : Type*) [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] where
  /-- Incoming annihilation vectors. -/
  incoming : ι → H
  /-- Incoming one-photon vectors. -/
  photon : ι → H
  /-- Outgoing annihilation vectors. -/
  outgoing : ι → H
  /-- Annihilation coefficients. -/
  α : ι → ι → ℂ
  /-- Creation coefficients. -/
  β : ι → ι → ℂ
  /-- The incoming state is the vacuum. -/
  vacuum : ∀ j, incoming j = 0
  /-- Distinct one-photon modes are orthogonal and normalized. -/
  orthonormal : Orthonormal ℂ photon
  /-- Linear mode transformation evaluated on the vacuum. -/
  mixing : ∀ i, outgoing i = ∑ j, (α i j • incoming j + β i j • photon j)

namespace VacuumMixing

variable (M : VacuumMixing ι H)

/-- The mean occupation in each output mode is the squared norm of its creation row. -/
lemma occupation_eq (i : ι) : ‖M.outgoing i‖ ^ 2 = ∑ j, ‖M.β i j‖ ^ 2 := by
  rw [M.mixing]
  simp only [M.vacuum, smul_zero, zero_add]
  apply Complex.ofReal_injective
  have h := M.orthonormal.inner_sum (M.β i) (M.β i) Finset.univ
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] at h
  simpa only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.conj_mul'] using h

/-!
## B. Energy of the outgoing field
-/

/-- Zero-point energy of finitely many modes with angular frequencies `ω`. -/
def vacuumEnergy (ω : ι → ℝ) : ℝ := ∑ i, ℏ * ω i * (1 / 2)

/-- Final energy including the outgoing zero-point contribution. -/
def fieldEnergy (ω : ι → ℝ) : ℝ := ∑ i, ℏ * ω i * (‖M.outgoing i‖ ^ 2 + 1 / 2)

/-- Radiation energy above the outgoing vacuum. -/
def radiation (ω : ι → ℝ) : ℝ := ∑ i, ℏ * ω i * ∑ j, ‖M.β i j‖ ^ 2

lemma fieldEnergy_eq (ω : ι → ℝ) : M.fieldEnergy ω = M.radiation ω + vacuumEnergy ω := by
  simp only [fieldEnergy, M.occupation_eq, mul_add, Finset.sum_add_distrib, radiation, vacuumEnergy]

lemma radiation_nonneg (ω : ι → ℝ) (hω : ∀ i, 0 ≤ ω i) : 0 ≤ M.radiation ω :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg ℏ_nonneg (hω i))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- At positive frequencies, all nonzero creation amplitudes cost energy. -/
lemma radiation_eq_zero_iff (ω : ι → ℝ) (hω : ∀ i, 0 < ω i) :
    M.radiation ω = 0 ↔ ∀ i j, M.β i j = 0 := by
  have hn (i : ι) := Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ sq_nonneg ‖M.β i j‖
  unfold radiation
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (mul_pos ℏ_pos (hω i)).le (hn i)]
  simp only [Finset.mem_univ, forall_true_left]
  refine forall_congr' fun i ↦ ?_
  rw [mul_eq_zero, or_iff_right (mul_pos ℏ_pos (hω i)).ne',
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg ‖M.β i j‖]
  simp

/-- For different initial and final cavities the change in vacuum energy must be retained. -/
lemma drive_eq (ω₀ ω₁ : ι → ℝ) (drive loss : ℝ)
    (h : vacuumEnergy ω₀ + drive = M.fieldEnergy ω₁ + loss) :
    drive = M.radiation ω₁ + loss + (vacuumEnergy ω₁ - vacuumEnergy ω₀) := by
  rw [fieldEnergy_eq] at h
  linarith only [h]

/-- Restoring the cavity makes the drive pay for at least the radiation. -/
lemma cyclic_drive_bound (ω : ι → ℝ) (drive loss : ℝ) (hloss : 0 ≤ loss)
    (h : vacuumEnergy ω + drive = M.fieldEnergy ω + loss) :
    M.radiation ω ≤ drive := by
  linarith only [M.drive_eq ω ω drive loss h, hloss]

/-- For a cyclic cavity with positive frequencies the drive pays only losses exactly
when every creation coefficient vanishes. -/
lemma cyclic_drive_eq_loss_iff (ω : ι → ℝ) (hω : ∀ i, 0 < ω i) (drive loss : ℝ)
    (h : vacuumEnergy ω + drive = M.fieldEnergy ω + loss) :
    drive = loss ↔ ∀ i j, M.β i j = 0 := by
  rw [← M.radiation_eq_zero_iff ω hω, M.drive_eq ω ω drive loss h]
  simp

end VacuumMixing

end
end QuantumMechanics.DynamicalCasimir
