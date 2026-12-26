/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.NonuniformCentre
public import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!

# Curvature drift from three-dimensional Lorentz motion

An exact splitting of the velocity of the instantaneous guiding centre.

## i. Overview

Write the signed gyrofrequency vector as the direction field `b` divided by the
reciprocal frequency `k`. We use the magnetic force convention `v × B`, with charge
over mass absorbed into the signed frequency. There is no electric force.
Both fields are static and need only be differentiable at the orbit.

Differentiate the instantaneous centre and split the resulting quadratic form
into parallel and transverse contributions. The purely parallel term gives the
field-line curvature drift. All remaining terms are retained explicitly.

## ii. Key results

- `Motion.energy_eq` conserves the Cartesian squared speed.
- `parallel_turn` isolates curvature even for varying frequency.
- `Motion.centre_deriv` derives the full centre equation without averaging.

## iii. Table of contents

- A. Magnetic trajectory
- B. Splitting the field derivative

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics.
  [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public noncomputable section

namespace Plasma.Gyro

open Matrix

/-!

## A. Magnetic trajectory

-/

/-- Cartesian components. Norm estimates use the maximum coordinate norm. -/
abbrev Vec := Fin 3 → ℝ

/-- Classical motion in a static magnetic field, normalized on the orbit. -/
structure Motion (b : Vec → Vec) (k : Vec → ℝ) (x v : ℝ → Vec) : Prop where
  /-- Unit field direction. -/
  unit : ∀ t, b (x t) ⬝ᵥ b (x t) = 1
  /-- Nonzero reciprocal frequency. -/
  nz : ∀ t, k (x t) ≠ 0
  /-- Spatial regularity of direction. -/
  dir : ∀ t, DifferentiableAt ℝ b (x t)
  /-- Spatial regularity of reciprocal frequency. -/
  freq : ∀ t, DifferentiableAt ℝ k (x t)
  /-- Kinematic equation. -/
  position : ∀ t, HasDerivAt x (v t) t
  /-- Magnetic acceleration. -/
  velocity : ∀ t, HasDerivAt v ((k (x t))⁻¹ • (v t ⨯₃ b (x t))) t

variable {b : Vec → Vec} {k : Vec → ℝ} {x v : ℝ → Vec}

/-- Conservation here uses the dot product, independently of the norm used for errors. -/
lemma Motion.energy_eq (h : Motion b k x v) (t : ℝ) : v t ⬝ᵥ v t = v 0 ⬝ᵥ v 0 := by
  have he (s : ℝ) : HasDerivAt (fun u => v u ⬝ᵥ v u) 0 s := by
    have hd (i : Fin 3) := (hasDerivAt_pi.mp (h.velocity s)) i
    have hs (i : Fin 3) := (hd i).mul (hd i)
    simp only [vec3_dotProduct]
    refine (((hs 0).add (hs 1)).add (hs 2)).congr_deriv ?_
    simp [cross_apply]
    ring
  exact is_const_of_deriv_eq_zero (f := fun s => v s ⬝ᵥ v s)
    (fun s => (he s).differentiableAt) (fun s => (he s).deriv) t 0

/-- Reciprocal gyrofrequency vector. -/
def weight (b : Vec → Vec) (k : Vec → ℝ) (z : Vec) := k z • b z

/-- Centre evaluated on a trajectory. -/
def centre (b : Vec → Vec) (k : Vec → ℝ) (x v : ℝ → Vec) (t : ℝ) :=
  x t + v t ⨯₃ weight b k (x t)

private lemma cross_deriv {u w : ℝ → Vec} {p q : Vec} {t : ℝ}
    (hu : HasDerivAt u p t) (hw : HasDerivAt w q t) :
    HasDerivAt (fun s => u s ⨯₃ w s) (p ⨯₃ w t + u t ⨯₃ q) t := by
  have h (i j : Fin 3) := (((hasDerivAt_pi.mp hu) i).mul ((hasDerivAt_pi.mp hw) j)).sub
    (((hasDerivAt_pi.mp hu) j).mul ((hasDerivAt_pi.mp hw) i))
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp [cross_apply]
  · exact (h 1 2).congr_deriv (by ring)
  · exact (h 2 0).congr_deriv (by ring)
  · exact (h 0 1).congr_deriv (by ring)

/-!

## B. Splitting the field derivative

-/

/-- Field-line curvature vector. -/
def curvature (b : Vec → Vec) (z : Vec) := fderiv ℝ b z (b z)

/-- Velocity along the magnetic line. -/
def along (d u : Vec) := (u ⬝ᵥ d) • d

/-- Curvature contribution with signed reciprocal frequency. -/
def bend (b : Vec → Vec) (k : Vec → ℝ) (z u : Vec) :=
  ((u ⬝ᵥ b z) ^ 2 * k z) • (b z ⨯₃ curvature b z)

/-- Parallel streaming plus the curvature drift. -/
def transport (b : Vec → Vec) (k : Vec → ℝ) (z u : Vec) :=
  along (b z) u + bend b k z u

/-- Terms containing at least one transverse velocity factor. -/
def residual (b : Vec → Vec) (k : Vec → ℝ) (z u : Vec) :=
  let a := along (b z) u
  let D := fderiv ℝ (weight b k) z
  (u - a) ⨯₃ D u + a ⨯₃ D (u - a)

/-- Changes in field strength cancel in the purely parallel part. -/
lemma parallel_turn {z : Vec} (hb : DifferentiableAt ℝ b z)
    (hk : DifferentiableAt ℝ k z) (u : Vec) :
    along (b z) u ⨯₃ fderiv ℝ (weight b k) z (along (b z) u) = bend b k z u := by
  have hd := (hk.hasFDerivAt.smul hb.hasFDerivAt).fderiv
  unfold along bend curvature weight
  change _ ⨯₃ fderiv ℝ (k • b) z _ = _
  rw [hd]
  let w := (u ⬝ᵥ b z) • b z
  change w ⨯₃ (k z • fderiv ℝ b z w + fderiv ℝ k z w • b z) = _
  unfold w
  simp only [map_smul, LinearMap.smul_apply, map_add, cross_self, smul_zero, add_zero,
    smul_smul]
  congr 1
  ring

private lemma cancel {d : Vec} {c : ℝ} (hd : d ⬝ᵥ d = 1) (hc : c ≠ 0) (u : Vec) :
    u + (c⁻¹ • (u ⨯₃ d)) ⨯₃ (c • d) = along d u := by
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_inv_smul₀ hc,
    cross_cross_eq_smul_sub_smul, hd, one_smul, along]
  abel

/-- Exact centre velocity in a turning field with spatially varying magnitude. -/
lemma Motion.centre_deriv (h : Motion b k x v) (t : ℝ) :
    HasDerivAt (centre b k x v)
      (transport b k (x t) (v t) + residual b k (x t) (v t)) t := by
  have hw : DifferentiableAt ℝ (weight b k) (x t) := (h.freq t).smul (h.dir t)
  have hd := hw.hasFDerivAt.comp_hasDerivAt t (h.position t)
  refine ((h.position t).add (cross_deriv (h.velocity t) hd)).congr_deriv ?_
  change v t + (((k (x t))⁻¹ • (v t ⨯₃ b (x t))) ⨯₃ (k (x t) • b (x t)) +
    v t ⨯₃ fderiv ℝ (weight b k) (x t) (v t)) = _
  rw [← add_assoc, cancel (h.unit t) (h.nz t), transport,
    ← parallel_turn (h.dir t) (h.freq t)]
  simp only [residual, map_sub, LinearMap.sub_apply]
  abel

end Plasma.Gyro
