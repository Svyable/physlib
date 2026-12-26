/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Double adiabatic pressure evolution

The two Chew, Goldberger and Low invariants along a fluid trajectory.

## i. Overview

Write `d` for the velocity divergence and `s` for the rate of strain along the
field. Continuity gives the density rate `-d ρ` and ideal induction gives the
field strength rate `(s - d) B`. The gyrotropic pressure equations assign distinct
rates to the perpendicular and parallel pressures. We allow a source in each
equation and compute exactly how it changes the corresponding invariant.

## ii. Key results

- `FluidDynamics.DoubleAdiabatic.hasDerivAt_perpendicular` gives the transverse rate.
- `FluidDynamics.DoubleAdiabatic.hasDerivAt_parallel` gives the longitudinal rate.
- `FluidDynamics.DoubleAdiabatic.invariants_eq` proves both conservation laws.

## iii. Table of contents

- A. Source terms
- B. Conservation

## iv. References

* G. F. Chew, M. L. Goldberger and F. E. Low, The Boltzmann equation and the
  one-fluid hydromagnetic equations in the absence of particle collisions,
  1956. [ref: chew_goldberger_low_1956]
-/

@[expose] public noncomputable section

namespace FluidDynamics.DoubleAdiabatic

open Set

/-!

## A. Source terms

-/

/-- Perpendicular pressure per unit density and field strength. -/
def perpendicular (ρ B p : ℝ → ℝ) (t : ℝ) : ℝ := p t / (ρ t * B t)

/-- Parallel pressure rescaled by the square of the field and the cube of density. -/
def parallel (ρ B p : ℝ → ℝ) (t : ℝ) : ℝ := p t * B t ^ 2 / ρ t ^ 3

variable {ρ B p q : ℝ → ℝ} {t d s Q : ℝ}

/-- Only the perpendicular pressure source changes the perpendicular invariant. -/
lemma hasDerivAt_perpendicular (hr : 0 < ρ t) (hb : 0 < B t)
    (hρ : HasDerivAt ρ (-d * ρ t) t) (hB : HasDerivAt B ((s - d) * B t) t)
    (hp : HasDerivAt p ((s - 2 * d) * p t + Q) t) :
    HasDerivAt (perpendicular ρ B p) (Q / (ρ t * B t)) t := by
  refine (hp.div (hρ.mul hB) (mul_pos hr hb).ne').congr_deriv ?_
  simp only [Pi.mul_apply]
  field_simp
  ring

/-- The parallel pressure source is weighted by the square of the field strength. -/
lemma hasDerivAt_parallel (hr : 0 < ρ t)
    (hρ : HasDerivAt ρ (-d * ρ t) t) (hB : HasDerivAt B ((s - d) * B t) t)
    (hq : HasDerivAt q (-(2 * s + d) * q t + Q) t) :
    HasDerivAt (parallel ρ B q) (Q * B t ^ 2 / ρ t ^ 3) t := by
  have hn := hq.mul (hB.mul hB)
  have hd := (hρ.mul hρ).mul hρ
  have hne : (ρ * ρ * ρ) t ≠ 0 := (mul_pos (mul_pos hr hr) hr).ne'
  have h := hn.div hd hne
  unfold parallel
  simp only [pow_succ, pow_zero, one_mul]
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply]
  field_simp
  ring

/-!

## B. Conservation

-/

private lemma endpoint_eq {a b : ℝ} {g : ℝ → ℝ} (hab : a ≤ b)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g 0 t) : g b = g a := by
  rcases hab.eq_or_lt with rfl | hlt
  · rfl
  obtain ⟨_, _, h⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hlt
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => hg t (Ioo_subset_Icc_self ht))
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp h.symm).resolve_right (sub_ne_zero.mpr hlt.ne'))

/-- The two source-free pressure equations imply simultaneous conservation for
arbitrary time-dependent compression and strain along the field. -/
lemma invariants_eq {a b : ℝ} (hab : a ≤ b) (div strain : ℝ → ℝ)
    (hr : ∀ t ∈ Icc a b, 0 < ρ t) (hb : ∀ t ∈ Icc a b, 0 < B t)
    (hρ : ∀ t ∈ Icc a b, HasDerivAt ρ (-div t * ρ t) t)
    (hB : ∀ t ∈ Icc a b, HasDerivAt B ((strain t - div t) * B t) t)
    (hp : ∀ t ∈ Icc a b, HasDerivAt p ((strain t - 2 * div t) * p t) t)
    (hq : ∀ t ∈ Icc a b, HasDerivAt q (-(2 * strain t + div t) * q t) t) :
    perpendicular ρ B p b = perpendicular ρ B p a ∧ parallel ρ B q b = parallel ρ B q a := by
  constructor
  · apply endpoint_eq hab
    intro t ht
    simpa using hasDerivAt_perpendicular (Q := 0) (p := p) (hr t ht) (hb t ht)
      (hρ t ht) (hB t ht) (by simpa using hp t ht)
  · apply endpoint_eq hab
    intro t ht
    simpa using hasDerivAt_parallel (Q := 0) (q := q) (hr t ht)
      (hρ t ht) (hB t ht) (by simpa using hq t ht)

end FluidDynamics.DoubleAdiabatic
