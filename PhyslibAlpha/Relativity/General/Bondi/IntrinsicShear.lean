/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Bondi.SkyDirections

/-!
# Intrinsic angular differentiation on the sky

Define shear and its double divergence by paths on orthonormal frames.

## i. Overview

A potential is given only on the sphere. We pull it back to orthonormal
frames, where the two great-circle paths give horizontal derivatives.
No value off the sphere is used in the operator. Smoothness is expressed
by the existence of a smooth radial extension. We transfer the electric
and magnetic identities from any such extension and prove that even
arbitrary extensions agreeing on frames give identical angular data.

## ii. Key results

- `sphere_electric` and `sphere_magnetic` give the two parity identities.
- `extension_independent` handles both components and the fourth-order source.

## iii. Table of contents

- A. Directions and frames
- B. Angular derivatives
- C. Parity identities

## iv. References

* Intrinsic restriction of the great-circle operators in `SkyGeodesic` and `SmoothShear`.
-/

@[expose] public section

namespace GeneralRelativity.Bondi.Sky

open Leg

open scoped ContDiff

/-!
## A. Directions and frames
-/

/-- Pull a potential on the unit sphere back to the orthonormal frames. -/
def onFrames (f : Direction → ℝ) (v : SkyFrame) : ℝ := f (direction v)

/-- Restrict a function of nine entries to genuine orthonormal frames. -/
def restrictFrame (F : Entries → ℝ) (v : SkyFrame) : ℝ := F v.val

/-- Smoothness by extension. The extension is never used to define a derivative. -/
def SmoothPotential (f : Direction → ℝ) : Prop :=
  ∃ F : Entries → ℝ, ContDiff ℝ ∞ F ∧ RadialScalar F ∧ onFrames f = restrictFrame F

/-- A radial field gives a well-defined potential on the sphere. -/
lemma radial_descent {F : Entries → ℝ} (h : RadialScalar F) :
    ∃! f : Direction → ℝ, onFrames f = restrictFrame F := by
  let f : Direction → ℝ := fun n => F (fun p => n.val p.2)
  have hf : onFrames f = restrictFrame F := by
    funext v
    exact h _ _ (fun _ => rfl)
  refine ⟨f, hf, fun g hg => ?_⟩
  funext n
  obtain ⟨v, rfl⟩ := direction_surjective n
  exact congrFun (hg.trans hf.symm) v

/-!
## B. Angular derivatives
-/

/-- Derivative along the first great circle with parallel tangent axes. -/
noncomputable def sphereDx (p : SkyFrame → ℝ) (v : SkyFrame) : ℝ :=
  deriv (fun t => p ⟨alongEast v.val t, alongEast_frame v.property t⟩) 0

/-- Derivative along the perpendicular great circle. -/
noncomputable def sphereDy (p : SkyFrame → ℝ) (v : SkyFrame) : ℝ :=
  deriv (fun t => p ⟨alongNorth v.val t, alongNorth_frame v.property t⟩) 0

/-- Twice the plus component of the trace-free Hessian. -/
noncomputable def spherePlus (p : SkyFrame → ℝ) : SkyFrame → ℝ :=
  sphereDx (sphereDx p) - sphereDy (sphereDy p)

/-- Twice the cross component of the trace-free Hessian. -/
noncomputable def sphereCross (p : SkyFrame → ℝ) : SkyFrame → ℝ :=
  sphereDx (sphereDy p) + sphereDy (sphereDx p)

/-- Scalar Laplacian on a direction field pulled back to frames. -/
noncomputable def sphereLap (p : SkyFrame → ℝ) : SkyFrame → ℝ :=
  sphereDx (sphereDx p) + sphereDy (sphereDy p)

/-- Double divergence of the tensor with doubled components p and q. -/
noncomputable def sphereDiv (p q : SkyFrame → ℝ) : SkyFrame → ℝ :=
  sphereDx (sphereDx p + sphereDy q) + sphereDy (sphereDx q - sphereDy p)

/-- The electric scalar source reconstructed entirely on the unit sphere. -/
noncomputable def sphereSource (p : SkyFrame → ℝ) (v : SkyFrame) : ℝ :=
  (sphereLap (sphereLap p) v + sphereLap p v + sphereLap p v) / 2

/-- Restriction commutes with the angular Laplacian. -/
lemma restrict_lap (F : Entries → ℝ) :
    sphereLap (restrictFrame F) = restrictFrame (lapFn F) := rfl

/-- Both applications of the Laplacian can be computed on frames alone. -/
lemma restrict_source (F : Entries → ℝ) :
    sphereSource (restrictFrame F) = restrictFrame (electricSource F) := by
  funext v
  unfold sphereSource
  rw [restrict_lap, restrict_lap]
  rfl

/-- Equality on frames suffices, even for fourth derivatives. This is a congruence
of the derivative operators and makes no assertion about differentiability. -/
lemma extension_independent {F G : Entries → ℝ}
    (h : ∀ v, IsFrame v → F v = G v) :
    restrictFrame (plusFn F) = restrictFrame (plusFn G) ∧
    restrictFrame (crossFn F) = restrictFrame (crossFn G) ∧
    restrictFrame (electricSource F) = restrictFrame (electricSource G) := by
  have he : restrictFrame F = restrictFrame G := funext fun v => h v.val v.property
  rw [← restrict_source, ← restrict_source]
  exact ⟨congrArg spherePlus he, congrArg sphereCross he, congrArg sphereSource he⟩

/-!
## C. Parity identities
-/

/-- The shifted bi-Laplacian identity for a potential on the sphere. -/
lemma sphere_electric {f : Direction → ℝ} (hf : SmoothPotential f) :
    sphereDiv (spherePlus (onFrames f)) (sphereCross (onFrames f)) =
      sphereLap (sphereLap (onFrames f)) + sphereLap (onFrames f) + sphereLap (onFrames f) := by
  obtain ⟨F, hF, hs, he⟩ := hf
  rw [he, restrict_lap, restrict_lap]
  exact congrArg restrictFrame (smooth_electric hF hs)

/-- The rotated shear makes no contribution to the scalar double divergence. -/
lemma sphere_magnetic {f : Direction → ℝ} (hf : SmoothPotential f) :
    sphereDiv (-(sphereCross (onFrames f))) (spherePlus (onFrames f)) = 0 := by
  obtain ⟨F, hF, hs, he⟩ := hf
  rw [he]
  exact congrArg restrictFrame (smooth_magnetic hF hs)

end GeneralRelativity.Bondi.Sky
