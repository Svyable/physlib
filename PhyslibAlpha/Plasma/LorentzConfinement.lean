/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.CurvatureError
public import PhyslibAlpha.Plasma.RadialProfile
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith

/-!

# Confinement of Lorentz particles near a reduced helical trajectory

Finite-time survival and contact certificates for a radial observable.

## i. Overview

Let a separate trajectory follow a Lipschitz velocity field. Compare that field
with parallel transport plus curvature drift on the Lorentz orbit. The radial
component of the reduced velocity need only match the helical model up to a
bounded defect after division by the positive radial profile.

There are two different errors. A spatial error changes the wall label before
integration of the reciprocal profile. A rate defect changes the excursion in
the transformed coordinate. The resulting sufficient tests leave an undecided
interval when the errors are nonzero.

## ii. Key results

- `profile_error` integrates a projected velocity defect on a finite interval.
- `wall_bounds` gives both safety and contact tests for the actual particle.
- `lorentz_confined` gives a whole-window guarantee uniform in the mode phase.

## iii. Table of contents

- A. Projected dynamics
- B. Transfer to the particle

## iv. References

* L. Spitzer, The Stellarator Concept. [ref: spitzer1958stellarator]
-/

@[expose] public noncomputable section

namespace Plasma.Stellarator

open Gyro Cyclotron Set
open scoped NNReal

/-!

## A. Projected dynamics

-/

/-- Mismatch in the reciprocal-profile coordinate for the reduced velocity field. -/
def defect (ρ : Vec → ℝ) (a : ℝ → ℝ) (U : ℝ → Vec → Vec) (ω : ℝ)
    (q : ℂ) (s : ℝ) (z : Vec) : ℝ :=
  (a (ρ z))⁻¹ * fderiv ℝ ρ z (U s z) - (spin ω s * q).re

variable {ρ : Vec → ℝ} {a : ℝ → ℝ} {U : ℝ → Vec → Vec} {y : ℝ → Vec}
    {ω η M T : ℝ} {q : ℂ}

/-- Accumulate the defect on the observed window without assumptions at later times. -/
lemma profile_error (hc : Continuous a) (hp : ∀ u, 0 < a u)
    (hy : ∀ s ∈ Icc 0 T, HasDerivAt y (U s (y s)) s)
    (hd : ∀ s ∈ Icc 0 T, DifferentiableAt ℝ ρ (y s))
    (he : ∀ s ∈ Ico 0 T, |defect ρ a U ω q s (y s)| ≤ η)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |clearance a (ρ (y 0)) (ρ (y t)) - excursion ω q t| ≤ η * t := by
  let f (s : ℝ) := clearance a (ρ (y 0)) (ρ (y s)) - excursion ω q s
  have hf (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt f (defect ρ a U ω q s (y s)) s := by
    have hr := (hd s hs).hasFDerivAt.comp_hasDerivAt s (hy s hs)
    have hi := ((hc.inv₀ (fun u => (hp u).ne')).integral_hasStrictDerivAt
      (ρ (y 0)) (ρ (y s))).hasDerivAt
    exact (hi.comp s hr).sub (hasDerivAt_excursion ω q s)
  have hb := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs => (hf s hs).hasDerivWithinAt) (by simpa only [Real.norm_eq_abs] using he) t ht
  have hz : f 0 = 0 := by simp [f, clearance, excursion_zero]
  rw [hz, sub_zero, sub_zero, Real.norm_eq_abs] at hb
  exact hb

/-!

## B. Transfer to the particle

-/

/-- A uniform spatial allowance for transferring a reduced trajectory over a window. -/
structure Comparison (b : Vec → Vec) (k : Vec → ℝ) (x v y : ℝ → Vec)
    (U : ℝ → Vec → Vec) (T E : ℝ) (K : ℝ≥0) (δ ε : ℝ) : Prop where
  /-- Spatial regularity of the reduced field. -/
  lip : ∀ s, LipschitzWith K (U s)
  /-- Independent reduced trajectory. -/
  path : ∀ s ∈ Icc 0 T, HasDerivAt y (U s (y s)) s
  /-- Initial distance from the instantaneous centre. -/
  initial : dist (Gyro.centre b k x v 0) (y 0) ≤ δ
  /-- Local cost, including curvature transport mismatch and the shift of base point. -/
  localCost : ∀ s ∈ Ico 0 T, turnCost b k (x s) (v s) +
    dist (transport b k (x s) (v s)) (U s (x s)) + K * radius b k (x s) (v s) ≤ ε
  /-- Reserve for the gyroradius and accumulated trajectory discrepancy. -/
  reserve : ∀ s ∈ Icc 0 T, radius b k (x s) (v s) + gronwallBound δ K ε s ≤ E

variable {b : Vec → Vec} {k : Vec → ℝ} {x v : ℝ → Vec}
    {E δ ε R : ℝ} {K L : ℝ≥0}

/-- A two-sided test for the particle, including the final gyroradius. -/
lemma wall_bounds (h : Gyro.Motion b k x v) (c : Comparison b k x v y U T E K δ ε)
    (hc : Continuous a) (hp : ∀ u, 0 < a u) (hm : ∀ u, a u ≤ M)
    (hl : LipschitzWith L ρ) (hd : ∀ s ∈ Icc 0 T, DifferentiableAt ℝ ρ (y s))
    (he : ∀ s ∈ Ico 0 T, |defect ρ a U ω q s (y s)| ≤ η)
    {t : ℝ} (ht : t ∈ Icc 0 T) (R : ℝ) :
    (excursion ω q t + η * t < clearance a (ρ (y 0)) (R - L * E) → ρ (x t) < R) ∧
    (clearance a (ρ (y 0)) (R + L * E) ≤ excursion ω q t - η * t → R ≤ ρ (x t)) := by
  have hx := h.orbit_error ht.1 c.lip
    (fun s hs => c.path s ⟨hs.1, hs.2.trans ht.2⟩) c.initial
    (fun s hs => c.localCost s ⟨hs.1, hs.2.trans_le ht.2⟩)
  have hr := (hl.dist_le_mul (x t) (y t)).trans
    (mul_le_mul_of_nonneg_left (hx.trans (c.reserve t ht)) L.coe_nonneg)
  rw [Real.dist_eq, abs_le] at hr
  have ha := abs_le.mp (profile_error hc hp c.path hd he ht)
  obtain ⟨F, hf, _⟩ := exists_profile_chart hc hp hm (ρ (y 0))
  constructor
  · intro hs
    have hb : F (ρ (y t)) < F (R - L * E) := by rw [hf, hf]; linarith
    linarith [F.strictMono.lt_iff_lt.mp hb]
  · intro hs
    have hb : F (R + L * E) ≤ F (ρ (y t)) := by rw [hf, hf]; linarith
    linarith [F.le_iff_le.mp hb]

/-- The helical peak with a rate reserve fits inside the reduced clearance. -/
lemma lorentz_confined (h : Gyro.Motion b k x v) (c : Comparison b k x v y U T E K δ ε)
    (hc : Continuous a) (hp : ∀ u, 0 < a u) (hm : ∀ u, a u ≤ M)
    (hl : LipschitzWith L ρ) (hd : ∀ s ∈ Icc 0 T, DifferentiableAt ℝ ρ (y s))
    (he : ∀ s ∈ Ico 0 T, |defect ρ a U ω q s (y s)| ≤ η) (hη : 0 ≤ η)
    (hs : helicalPeak ω ‖q‖ T + η * T < clearance a (ρ (y 0)) (R - L * E)) :
    ∀ t ∈ Icc 0 T, ρ (x t) < R := by
  intro t ht
  apply (wall_bounds h c hc hp hm hl hd he ht R).1
  exact lt_of_le_of_lt (add_le_add (excursion_le_peak ω ht q)
    (mul_le_mul_of_nonneg_left ht.2 hη)) hs

end Plasma.Stellarator
