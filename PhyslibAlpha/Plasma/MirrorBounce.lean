/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.AdiabaticConfinement
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Bounce dynamics in a parabolic mirror

A trapped orbit in a quadratic well admits an exact time and amplitude test.

## i. Overview

Consider the reduced parallel dynamics at fixed moment μ and unit mass
with field strength B₀ + G z². The force is minus the derivative of the
magnetic potential. For positive μ and G the angular frequency satisfies
ω² = 2 μ G. A difference energy proves uniqueness for a launch from
the midplane. A wall at the turning point counts as contact.

## ii. Key results

- `Bounce.orbit` gives both coordinates of every midplane launch.
- `Bounce.first_turn` gives the first positive zero of the velocity.
- `Bounce.contact` characterizes loss to a wall during the outward leg.

## iii. Table of contents

- A. Parallel dynamics
- B. Turning points and contact

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics.
  [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public noncomputable section

namespace Plasma.Gyro

open Real Set

/-!

## A. Parallel dynamics

-/

/-- Parallel dynamics in a harmonic well of squared frequency `κ`. -/
structure Bounce (κ : ℝ) (z u : ℝ → ℝ) : Prop where
  /-- Velocity along the field. -/
  position : ∀ t, HasDerivAt z (u t) t
  /-- Linear restoring force. -/
  velocity : ∀ t, HasDerivAt u (-κ * z t) t

variable {z u : ℝ → ℝ} {κ ω A : ℝ}

/-- Differentiate the magnetic potential to obtain the oscillator coefficient. -/
lemma mirror_force (μ B G y : ℝ) :
    -deriv (fun r => μ * (B + G * r ^ 2)) y = -(2 * μ * G) * y := by
  have h := ((((hasDerivAt_id' y).fun_pow 2).const_mul G).const_add B).const_mul μ
  have hd : HasDerivAt (fun r => μ * (B + G * r ^ 2)) _ y := h
  rw [hd.deriv]
  ring

/-- Twice the energy above the bottom of the well is conserved. -/
lemma Bounce.energy (h : Bounce κ z u) (t : ℝ) :
    u t ^ 2 + κ * z t ^ 2 = u 0 ^ 2 + κ * z 0 ^ 2 := by
  have hd (s : ℝ) : HasDerivAt (fun r => u r ^ 2 + κ * z r ^ 2) 0 s := by
    refine (((h.velocity s).fun_pow 2).add (((h.position s).fun_pow 2).const_mul κ)).congr_deriv ?_
    ring
  exact is_const_of_deriv_eq_zero (f := fun r => u r ^ 2 + κ * z r ^ 2)
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-- Sinusoidal solution with prescribed amplitude. -/
lemma harmonic_bounce (A ω : ℝ) :
    Bounce (ω ^ 2) (fun t => A * sin (ω * t)) (fun t => A * ω * cos (ω * t)) := by
  constructor
  · intro t
    refine (((hasDerivAt_sin _).comp t (hasDerivAt_const_mul (x := t) ω)).const_mul A
      ).congr_deriv ?_
    ring
  · intro t
    refine (((hasDerivAt_cos _).comp t (hasDerivAt_const_mul (x := t) ω)).const_mul
      (A * ω)).congr_deriv ?_
    ring

/-- Difference energy fixes the entire orbit from the initial data. -/
lemma Bounce.orbit (h : Bounce κ z u) (hw : 0 < ω) (hk : ω ^ 2 = κ)
    (hz : z 0 = 0) (hu : u 0 = A * ω) (t : ℝ) :
    z t = A * sin (ω * t) ∧ u t = A * ω * cos (ω * t) := by
  subst κ
  have hs := harmonic_bounce A ω
  have hd : Bounce (ω ^ 2) (fun r => z r - A * sin (ω * r))
      (fun r => u r - A * ω * cos (ω * r)) := by
    refine ⟨fun r => (h.position r).sub (hs.position r), fun r => ?_⟩
    refine ((h.velocity r).sub (hs.velocity r)).congr_deriv ?_
    ring
  have he := hd.energy t
  simp [hz, hu] at he
  have hn := mul_nonneg (sq_nonneg ω) (sq_nonneg (z t - A * sin (ω * t)))
  have hv := sq_nonneg (u t - A * ω * cos (ω * t))
  constructor
  · by_contra heq
    have hp := mul_pos (sq_pos_of_pos hw) (sq_pos_of_ne_zero (sub_ne_zero.mpr heq))
    linarith
  · by_contra heq
    linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr heq)]

/-!

## B. Turning points and contact

-/

/-- The outgoing orbit first stops at the quarter period. -/
lemma Bounce.first_turn (h : Bounce κ z u) (hw : 0 < ω) (hk : ω ^ 2 = κ)
    (ha : 0 < A) (hz : z 0 = 0) (hu : u 0 = A * ω) :
    z (π / 2 / ω) = A ∧ u (π / 2 / ω) = 0 ∧ ∀ t ∈ Ico 0 (π / 2 / ω), 0 < u t := by
  have he := h.orbit hw hk hz hu (π / 2 / ω)
  rw [mul_div_cancel₀ _ hw.ne', sin_pi_div_two, cos_pi_div_two, mul_one, mul_zero] at he
  refine ⟨he.1, he.2, fun t ht => ?_⟩
  rw [(h.orbit hw hk hz hu t).2]
  refine mul_pos (mul_pos ha hw) (cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
  · linarith [pi_pos, mul_nonneg hw.le ht.1]
  · rw [mul_comm]
    exact (lt_div_iff₀ hw).mp ht.2

/-- Amplitude is the exact threshold for wall contact on the first leg. -/
lemma Bounce.contact (h : Bounce κ z u) (hw : 0 < ω) (hk : ω ^ 2 = κ)
    (ha : 0 < A) (hz : z 0 = 0) (hu : u 0 = A * ω) (L : ℝ) :
    (∃ t ∈ Icc 0 (π / 2 / ω), L ≤ |z t|) ↔ L ≤ A := by
  constructor
  · rintro ⟨t, _, ht⟩
    rw [(h.orbit hw hk hz hu t).1, abs_mul, abs_of_pos ha] at ht
    exact ht.trans (mul_le_of_le_one_right ha.le (abs_sin_le_one _))
  · intro hl
    refine ⟨_, right_mem_Icc.mpr (show 0 ≤ π / 2 / ω by positivity), ?_⟩
    rwa [(h.first_turn hw hk ha hz hu).1, abs_of_pos ha]

end Plasma.Gyro
