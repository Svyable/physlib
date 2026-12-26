/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!

# The first adiabatic invariant in guiding centre motion

Magnetic moment conservation and a bound on its drift in a reduced static field model.

## i. Overview

Along a field line the perpendicular kinetic energy is the total energy less the
electric potential energy and the parallel kinetic energy. Dividing by the field
strength gives the magnetic moment. We differentiate this expression using the
parallel mirror force and the rates at which the particle samples the static fields.

The model permits an extra parallel force `F` and a total energy rate `P`. Only
the power left after subtracting the parallel work changes the magnetic moment.
The reduced mirror force is an input. This calculation does not estimate the
error in replacing a Lorentz orbit by its guiding centre.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.hasDerivAt_magneticMoment` gives the exact drift.
- `ClassicalMechanics.ChargedParticle.magneticMoment_drift_le` bounds accumulated drift.
- `ClassicalMechanics.ChargedParticle.magneticMoment_eq` proves the invariant.

## iii. Table of contents

- A. Motion along a field line
- B. Conservation and drift

## iv. References

* R. Fitzpatrick,
  Invariance of Magnetic Moment,
  [lecture notes](https://farside.ph.utexas.edu/teaching/plasma/lectures/node20.html).
  [ref: fitzpatrick_magnetic_moment]
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.ChargedParticle

open Set

variable (S : ChargedParticle)

/-!

## A. Motion along a field line

-/

/-- Magnetic moment from total energy `E`, signed parallel velocity `v`, electric potential
`φ` and positive field strength `B`, all sampled along the guiding centre trajectory. -/
def magneticMoment (E v φ B : ℝ → ℝ) (t : ℝ) : ℝ :=
  (E t - S.charge * φ t - S.mass * (v t * v t) / 2) / B t

/-- Local guiding centre equations in static fields with total power `P` and additional
parallel force `F`. The spatial derivatives along the line are `g` for field strength
and `h` for electric potential. -/
def GuidingCentreAt (E v φ B : ℝ → ℝ) (P F t : ℝ) : Prop :=
  0 < B t ∧ HasDerivAt E P t ∧ ∃ g h A : ℝ,
    HasDerivAt B (g * v t) t ∧ HasDerivAt φ (h * v t) t ∧ HasDerivAt v A t ∧
      S.mass * A = -S.magneticMoment E v φ B t * g - S.charge * h + F

variable {S} {E v φ B : ℝ → ℝ}

/-- The electric and mirror work cancel from the rate of the magnetic moment. -/
lemma hasDerivAt_magneticMoment {P F t : ℝ} (hm : S.GuidingCentreAt E v φ B P F t) :
    HasDerivAt (S.magneticMoment E v φ B) ((P - F * v t) / B t) t := by
  obtain ⟨hb, he, g, h, A, hB, hφ, hv, hf⟩ := hm
  have hk := (he.sub (hφ.const_mul S.charge)).sub
    (((hv.mul hv).const_mul S.mass).div_const 2)
  refine (hk.div hB hb.ne').congr_deriv ?_
  simp only [Pi.sub_apply, Pi.mul_apply]
  unfold magneticMoment at hf
  field_simp at hf ⊢
  linear_combination -v t * hf

/-!

## B. Conservation and drift

-/

/-- A bound on the unaccounted power in units of field strength gives a drift bound
linear in elapsed time. -/
lemma magneticMoment_drift_le {P F : ℝ → ℝ} {a b ε : ℝ} (hab : a ≤ b)
    (hm : ∀ t ∈ Icc a b, S.GuidingCentreAt E v φ B (P t) (F t) t)
    (hp : ∀ t ∈ Ioo a b, |P t - F t * v t| ≤ ε * B t) :
    |S.magneticMoment E v φ B b - S.magneticMoment E v φ B a| ≤ ε * (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hd (t : ℝ) (ht : t ∈ Icc a b) := hasDerivAt_magneticMoment (hm t ht)
  obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope (S.magneticMoment E v φ B)
    (fun t => (P t - F t * v t) / B t) hlt
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have hb := (hm c (Ioo_subset_Icc_self hc)).1
  have hn := sub_pos.mpr hlt
  rw [← div_le_iff₀ hn, ← abs_of_pos hn, ← abs_div, ← hs, abs_div, abs_of_pos hb]
  exact (div_le_iff₀ hb).mpr (hp c hc)

/-- The magnetic moment is invariant when the extra power is entirely parallel work.
This includes the unforced case of constant total energy. -/
lemma magneticMoment_eq {P F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hm : ∀ t ∈ Icc a b, S.GuidingCentreAt E v φ B (P t) (F t) t)
    (hp : ∀ t ∈ Ioo a b, P t = F t * v t) :
    S.magneticMoment E v φ B b = S.magneticMoment E v φ B a := by
  have h := magneticMoment_drift_le (ε := 0) hab hm (fun t ht => by simp [hp t ht])
  simpa [sub_eq_zero] using h

end ClassicalMechanics.ChargedParticle
