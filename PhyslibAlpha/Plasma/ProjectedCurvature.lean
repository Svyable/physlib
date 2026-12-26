/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.LorentzConfinement
import Mathlib.Tactic.Linarith

/-!

# Direct confinement from the projected curvature velocity

A radial error certificate that does not require a separate guiding-centre trajectory.

## i. Overview

Project the exact centre equation onto a flux label at the instantaneous centre.
Separate the discrepancy of the curvature model from the projected transverse
terms. A large tangential residual can have zero cost in this estimate. Only the
outward part of the particle displacement relative to the centre needs a reserve.

The radial profile and the helical mode are inputs. Their accuracy must be checked
on the interval of interest. A bound on the projected velocity error gives the
same robust survival test as for a forced scalar helical equation.

## ii. Key results

- `projected_error` bounds the accumulated error in reciprocal-profile coordinates.
- `projected_confined` transfers the robust helical test to the Lorentz trajectory.
- `projected_resonance` gives a sufficient lifetime at exact resonance.

## iii. Table of contents

- A. Projected velocity
- B. Survival certificates

## iv. References

* L. Spitzer, The Stellarator Concept. [ref: spitzer1958stellarator]
-/

@[expose] public noncomputable section

namespace Plasma.Stellarator

open Gyro Set

/-!

## A. Projected velocity

-/

/-- Signed radial rate at a centre `c`, in the coordinate of the reciprocal profile. -/
def radialRate (ρ : Vec → ℝ) (a : ℝ → ℝ) (c w : Vec) : ℝ :=
  (a (ρ c))⁻¹ * fderiv ℝ ρ c w

/-- Separate the helical fit to parallel plus curvature transport from the transverse error. -/
def radialCost (ρ : Vec → ℝ) (a : ℝ → ℝ) (b : Vec → Vec) (k : Vec → ℝ)
    (x v : ℝ → Vec) (ω : ℝ) (q : ℂ) (s : ℝ) : ℝ :=
  let c := centre b k x v s
  |radialRate ρ a c (transport b k (x s) (v s)) - (Cyclotron.spin ω s * q).re| +
    |radialRate ρ a c (residual b k (x s) (v s))|

variable {b : Vec → Vec} {k : Vec → ℝ} {x v : ℝ → Vec}
    {ρ : Vec → ℝ} {a : ℝ → ℝ} {ω η T R M d : ℝ} {q : ℂ}

/-- Direct estimate with no spatial Lipschitz constant for a comparison field. -/
lemma projected_error (h : Motion b k x v) (hc : Continuous a) (hp : ∀ u, 0 < a u)
    (hd : ∀ s ∈ Icc 0 T, DifferentiableAt ℝ ρ (centre b k x v s))
    (he : ∀ s ∈ Ico 0 T, radialCost ρ a b k x v ω q s ≤ η)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |clearance a (ρ (centre b k x v 0)) (ρ (centre b k x v t)) - excursion ω q t| ≤ η * t := by
  let U (s : ℝ) (_ : Vec) := transport b k (x s) (v s) + residual b k (x s) (v s)
  refine profile_error (U := U) hc hp (fun s _ => h.centre_deriv s) hd ?_ ht
  intro s hs
  refine le_trans ?_ (he s hs)
  simp only [defect, U, map_add, mul_add, radialCost, radialRate]
  rw [add_sub_right_comm]
  exact abs_add_le _ _

/-!

## B. Survival certificates

-/

/-- A bound on the outward offset and a robust helical clearance suffice for survival. -/
lemma projected_confined (h : Motion b k x v) (hc : Continuous a)
    (hp : ∀ u, 0 < a u) (hm : ∀ u, a u ≤ M)
    (hd : ∀ s ∈ Icc 0 T, DifferentiableAt ℝ ρ (centre b k x v s))
    (he : ∀ s ∈ Ico 0 T, radialCost ρ a b k x v ω q s ≤ η) (hη : 0 ≤ η)
    (ho : ∀ s ∈ Icc 0 T, ρ (x s) - ρ (centre b k x v s) ≤ d)
    (hs : Robust ω ‖q‖ η (clearance a (ρ (centre b k x v 0)) (R - d)) T) :
    ∀ t ∈ Icc 0 T, ρ (x t) < R := by
  intro t ht
  have he₁ := (abs_le.mp (projected_error h hc hp hd he ht)).2
  have he₂ := (robust_iff (norm_nonneg q) hη).mp hs t ht
  have he₃ : excursion ω q t ≤ ‖response ω t‖ * ‖q‖ :=
    (Complex.re_le_norm _).trans_eq (norm_mul _ _)
  obtain ⟨F, hf, _⟩ := exists_profile_chart hc hp hm (ρ (centre b k x v 0))
  have hl : F (ρ (centre b k x v t)) < F (R - d) := by rw [hf, hf]; linarith
  linarith [F.strictMono.lt_iff_lt.mp hl, ho t ht]

/-- Resonance allows a closed-form time with a projected rate reserve. -/
lemma projected_resonance (h : Motion b k x v) (hc : Continuous a)
    (hp : ∀ u, 0 < a u) (hm : ∀ u, a u ≤ M)
    (hd : ∀ s ∈ Icc 0 T, DifferentiableAt ℝ ρ (centre b k x v s))
    (he : ∀ s ∈ Ico 0 T, radialCost ρ a b k x v 0 q s ≤ η) (hη : 0 ≤ η)
    (ho : ∀ s ∈ Icc 0 T, ρ (x s) - ρ (centre b k x v s) ≤ d)
    (hq : q ≠ 0) (ht : 0 ≤ T)
    (hs : T < clearance a (ρ (centre b k x v 0)) (R - d) / (‖q‖ + η)) :
    ∀ t ∈ Icc 0 T, ρ (x t) < R :=
  projected_confined h hc hp hm hd he hη ho
    ((robust_resonance (norm_pos_iff.mpr hq) hη ht).mpr hs)

end Plasma.Stellarator
