/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Bondi.IntrinsicShear

/-!
# The quarter estimate for directions on the sphere

Refute the electric bound with the source and the shear defined by great circles.

## i. Overview

The potential is a function of a unit direction. The source and shear
are evaluated at frames above the sphere using only intrinsic derivatives.
The absolute source bound is attained, so the counterexample cannot be
explained by an overestimate of the source. We also transfer the magnetic
obstruction, which concerns a different class of tensors.

## ii. Key results

- `sphere_estimate_iff` transfers estimates in both directions for every constant.
- `sphere_witness` gives the normalized example and `sphere_quarter_fails` the refutation.
- `sphere_unbounded_magnetic` rules out any such estimate in magnetic parity.

## iii. Table of contents

- A. The uniform estimate
- B. Electric counterexample
- C. Magnetic obstruction

## iv. References

* Intrinsic versions of the results in `SkyAmplitude`.
-/

@[expose] public section

namespace GeneralRelativity.Bondi.Sky

open Leg

/-!
## A. The uniform estimate
-/

/-- Polarization amplitude for the doubled components on orthonormal frames. -/
noncomputable def sphereAmplitude (p q : SkyFrame → ℝ) (v : SkyFrame) : ℝ :=
  Real.sqrt ((p v / 2) ^ 2 + (q v / 2) ^ 2)

/-- Uniform electric estimate for smooth potentials defined on the unit sphere. -/
def SphereEstimate (K : ℝ) : Prop :=
  ∀ f : Direction → ℝ, SmoothPotential f →
    (∀ v, |sphereSource (onFrames f) v| ≤ 1) →
    ∀ v, sphereAmplitude (spherePlus (onFrames f)) (sphereCross (onFrames f)) v ≤ K

/-- Passing from ambient functions to functions on the sphere preserves all constants. -/
lemma sphere_estimate_iff (K : ℝ) : SphereEstimate K ↔ ElectricEstimate K := by
  constructor
  · intro h F hF hs hb v hv
    obtain ⟨f, he, _⟩ := radial_descent hs
    have ha := h f ⟨F, hF, hs, he⟩
    rw [he, restrict_source] at ha
    exact ha (fun w => hb w.val w.property) ⟨v, hv⟩
  · intro h f hf hb v
    obtain ⟨F, hF, hs, he⟩ := hf
    rw [he] at hb ⊢
    rw [restrict_source] at hb
    exact h F hF hs (fun w hw => hb ⟨w, hw⟩) v.val v.property

/-!
## B. Electric counterexample
-/

/-- The source reaches one and the shear exceeds a quarter at the north pole. -/
lemma sphere_witness :
    ∃ f : Direction → ℝ, SmoothPotential f ∧
      (∀ v, |sphereSource (onFrames f) v| ≤ 1) ∧
      (∃ v, sphereSource (onFrames f) v = 1) ∧
      38 / 143 ≤ sphereAmplitude (spherePlus (onFrames f)) (sphereCross (onFrames f))
        ⟨pole, pole_frame⟩ := by
  obtain ⟨F, hF, hs, hb, ⟨v, hv, he⟩, hp⟩ := smooth_witness
  obtain ⟨f, hr, _⟩ := radial_descent hs
  refine ⟨f, ⟨F, hF, hs, hr⟩, ?_⟩
  rw [hr, restrict_source]
  exact ⟨fun w => hb w.val w.property, ⟨⟨v, hv⟩, he⟩, hp⟩

/-- Necessary lower bound on any uniform constant, without an optimality claim. -/
lemma sphere_estimate_floor {K : ℝ} (h : SphereEstimate K) : 38 / 143 ≤ K :=
  estimate_floor ((sphere_estimate_iff K).mp h)

/-- The quarter bound fails even for purely electric shear on the sphere. -/
lemma sphere_quarter_fails : ¬ SphereEstimate (1 / 4) :=
  fun h => no_quarter_estimate ((sphere_estimate_iff _).mp h)

/-!
## C. Magnetic obstruction
-/

/-- After a parity rotation even zero double divergence permits arbitrarily large shear. -/
lemma sphere_unbounded_magnetic (M : ℝ) :
    ∃ f : Direction → ℝ, SmoothPotential f ∧
      sphereDiv (-(sphereCross (onFrames f))) (spherePlus (onFrames f)) = 0 ∧
      M < sphereAmplitude (-(sphereCross (onFrames f))) (spherePlus (onFrames f))
        ⟨pole, pole_frame⟩ := by
  obtain ⟨F, hF, hs, _, hp⟩ := unbounded_magnetic M
  obtain ⟨f, hr, _⟩ := radial_descent hs
  have hf : SmoothPotential f := ⟨F, hF, hs, hr⟩
  refine ⟨f, hf, sphere_magnetic hf, ?_⟩
  rw [hr]
  exact hp

end GeneralRelativity.Bondi.Sky
