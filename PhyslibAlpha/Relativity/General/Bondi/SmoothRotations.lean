/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Bondi.SkyGeodesic
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Tactic.DeriveFintype

/-!
# Smooth rotations of sky frames

Derive the three rotation brackets on smooth functions by Fréchet differentiation.

## i. Overview

Frame entries are coordinates in the ambient nine-dimensional vector space.
We work with smooth extensions to this space and evaluate on orthonormal
frames. Infinitesimal rotations act by derivatives along linear vector
fields. This approach imposes no polynomial or azimuthal restriction.

## ii. Key results

- `drive_commutator` reduces the bracket to the action on the frame itself.
- `smooth_horizontal` obtains the curvature term of the round sphere.

## iii. Table of contents

- A. Differentiation of smooth functions
- B. Rotation brackets

## iv. References

* Mathlib, `VectorField.fderiv_apply_lieBracket`.
-/

@[expose] public section

namespace GeneralRelativity.Bondi.Sky

open Leg
open scoped ContDiff

deriving instance Fintype for Leg

/-!
## A. Differentiation of smooth functions
-/

/-- Globally smooth real functions of the entries of a frame. -/
abbrev smoothFunctions : AddSubgroup (Entries → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : Entries => (0 : ℝ))
    exact contDiff_const
  add_mem' := by
    intro f g hf hg
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ g at hg
    change ContDiff ℝ ∞ (fun x => f x + g x)
    exact hf.add hg
  neg_mem' := by
    intro f hf
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ (fun x => -f x)
    exact hf.neg

/-- The ambient functions can be restricted to the orthonormal frame bundle. -/
abbrev SmoothField := ↥smoothFunctions

/-- Smoothness in the nine real variables. -/
lemma regular (f : SmoothField) : ContDiff ℝ ∞ (f : Entries → ℝ) := f.property

/-- Derivative along a linear vector field, closed on smooth functions. -/
noncomputable def drive (A : Entries →L[ℝ] Entries) : SmoothField →+ SmoothField where
  toFun f := ⟨fun v => fderiv ℝ (f : Entries → ℝ) v (A v),
    (contDiff_infty_iff_fderiv.mp (regular f)).2.clm_apply A.contDiff⟩
  map_zero' := by
    apply Subtype.ext
    funext v
    change fderiv ℝ (fun _ : Entries => (0 : ℝ)) v (A v) = 0
    simp
  map_add' f g := by
    apply Subtype.ext
    funext v
    change fderiv ℝ ((f : Entries → ℝ) + (g : Entries → ℝ)) v (A v) =
      fderiv ℝ (f : Entries → ℝ) v (A v) + fderiv ℝ (g : Entries → ℝ) v (A v)
    rw [fderiv_add ((contDiff_infty_iff_fderiv.mp (regular f)).1 v)
      ((contDiff_infty_iff_fderiv.mp (regular g)).1 v)]
    rfl

/-- The commutator of two frame differentiations is another frame differentiation.
Symmetry of the second derivative cancels the Hessian terms. -/
lemma drive_commutator (A B T : Entries →L[ℝ] Entries)
    (h : ∀ v, B (A v) - A (B v) = T v) (f : SmoothField) :
    drive A (drive B f) - drive B (drive A f) = drive T f := by
  apply Subtype.ext
  funext v
  have hc := VectorField.fderiv_apply_lieBracket (x := v) (regular f).contDiffAt
    (by simp) A.differentiableAt B.differentiableAt
  rw [VectorField.lieBracket, B.fderiv, A.fderiv, h] at hc
  exact hc.symm

/-!
## B. Rotation brackets
-/

/-- Velocity of the eastward great circle with parallel tangent basis. -/
noncomputable def eastVelocity : Entries →L[ℝ] Entries :=
  ContinuousLinearMap.pi fun (a, i) => match a with
    | radial => ContinuousLinearMap.proj (first, i)
    | first => -ContinuousLinearMap.proj (radial, i)
    | second => 0

/-- Velocity of the northward great circle with parallel tangent basis. -/
noncomputable def northVelocity : Entries →L[ℝ] Entries :=
  ContinuousLinearMap.pi fun (a, i) => match a with
    | radial => ContinuousLinearMap.proj (second, i)
    | first => 0
    | second => -ContinuousLinearMap.proj (radial, i)

/-- Velocity of a tangent rotation at fixed sky position. -/
noncomputable def spinVelocity : Entries →L[ℝ] Entries :=
  ContinuousLinearMap.pi fun (a, i) => match a with
    | radial => 0
    | first => ContinuousLinearMap.proj (second, i)
    | second => -ContinuousLinearMap.proj (first, i)

/-- Curvature of the round unit sphere from the two horizontal flows. -/
lemma smooth_horizontal (f : SmoothField) :
    drive eastVelocity (drive northVelocity f) - drive northVelocity (drive eastVelocity f) =
      drive spinVelocity f := by
  apply drive_commutator
  intro v
  funext ⟨a, i⟩
  cases a <;> simp [eastVelocity, northVelocity, spinVelocity]

/-- The vertical rotation sends the first horizontal generator to the second. -/
lemma smooth_rotate_east (f : SmoothField) :
    drive spinVelocity (drive eastVelocity f) - drive eastVelocity (drive spinVelocity f) =
      drive northVelocity f := by
  apply drive_commutator
  intro v
  funext ⟨a, i⟩
  cases a <;> simp [eastVelocity, northVelocity, spinVelocity]

/-- The reversed bracket of the second horizontal and vertical rotations. -/
lemma smooth_rotate_north (f : SmoothField) :
    drive northVelocity (drive spinVelocity f) - drive spinVelocity (drive northVelocity f) =
      drive eastVelocity f := by
  apply drive_commutator
  intro v
  funext ⟨a, i⟩
  cases a <;> simp [eastVelocity, northVelocity, spinVelocity]

end GeneralRelativity.Bondi.Sky
