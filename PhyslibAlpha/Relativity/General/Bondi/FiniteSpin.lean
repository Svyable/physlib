/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Bondi.IntrinsicEstimate
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Finite spin-two rotations on the sphere

Integrate the vertical generator and transport the counterexample through all angles.

## i. Overview

Hold the direction fixed and rotate the two tangent axes by an arbitrary
angle. The vertical derivative gives a pair of ordinary differential
equations. Applying the mean value theorem in a rotating basis gives
the exact double-angle formula. Consequently the electric amplitude
and the failure of the quarter bound are independent of this rotation.

## ii. Key results

- `sphere_spin_two` gives the transformation of both polarizations.
- `sphere_amplitude_invariant` gives the invariant amplitude.
- `rotated_counterexample` uses a single smooth potential for all angles.

## iii. Table of contents

- A. Tangent rotations
- B. Integration of the spin equations
- C. Polarization on the sphere

## iv. References

* The infinitesimal identity is proved in `SmoothShear`.
-/

@[expose] public section

namespace GeneralRelativity.Bondi.Sky

open Leg

open scoped ContDiff

/-!
## A. Tangent rotations
-/

/-- Rotate only the tangent axes, leaving the observation direction fixed. -/
noncomputable def roll (v : Entries) (t : ℝ) : Entries := fun (a, i) =>
  match a with
  | radial => v (radial, i)
  | first => Real.cos t * v (first, i) + Real.sin t * v (second, i)
  | second => Real.cos t * v (second, i) - Real.sin t * v (first, i)

private lemma roll_zero (v : Entries) : roll v 0 = v := by
  funext ⟨a, i⟩
  cases a <;> simp [roll]

private lemma rotation_dot (x y a b t : ℝ) :
    (Real.cos t * x + Real.sin t * y) * (Real.cos t * a + Real.sin t * b) +
    (Real.cos t * y - Real.sin t * x) * (Real.cos t * b - Real.sin t * a) =
    x * a + y * b := by
  calc
    _ = (Real.sin t ^ 2 + Real.cos t ^ 2) * (x * a + y * b) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, one_mul]

/-- Rotating the tangent axes preserves the orthonormal frame equations. -/
lemma roll_frame {v : Entries} (hv : IsFrame v) (t : ℝ) : IsFrame (roll v t) := by
  intro i j
  rw [← hv i j]
  simp only [gram, coord, east, north, MvPolynomial.mkDerivation_X, map_add, map_mul,
    MvPolynomial.eval_X, roll, add_assoc]
  rw [rotation_dot]

/-- Finite rotation in a fiber of the frame projection. -/
noncomputable def rotateFrame (v : SkyFrame) (t : ℝ) : SkyFrame :=
  ⟨roll v.val t, roll_frame v.property t⟩

lemma rotate_direction (v : SkyFrame) (t : ℝ) : direction (rotateFrame v t) = direction v :=
  rfl

private lemma roll_tangent (v : Entries) (t : ℝ) :
    HasDerivAt (roll v) (spinVelocity (roll v t)) t := by
  apply hasDerivAt_pi.mpr
  rintro ⟨a, i⟩
  cases a
  · exact hasDerivAt_const _ (v (radial, i))
  · change HasDerivAt (fun s => Real.cos s * v (first, i) + Real.sin s * v (second, i))
      (Real.cos t * v (second, i) - Real.sin t * v (first, i)) t
    convert ((Real.hasDerivAt_cos t).mul_const (v (first, i))).add
      ((Real.hasDerivAt_sin t).mul_const (v (second, i))) using 1
    ring
  · change HasDerivAt (fun s => Real.cos s * v (second, i) - Real.sin s * v (first, i))
      (-(Real.cos t * v (first, i) + Real.sin t * v (second, i))) t
    convert ((Real.hasDerivAt_cos t).mul_const (v (second, i))).sub
      ((Real.hasDerivAt_sin t).mul_const (v (first, i))) using 1
    ring

/-!
## B. Integration of the spin equations
-/

private lemma spin_solution (p q : ℝ → ℝ)
    (hp : ∀ s, HasDerivAt p (q s + q s) s)
    (hq : ∀ s, HasDerivAt q (-(p s + p s)) s) (t : ℝ) :
    p t = Real.cos (2 * t) * p 0 + Real.sin (2 * t) * q 0 := by
  let g := fun s => Real.cos (2 * (t - s)) * p s + Real.sin (2 * (t - s)) * q s
  have hd (s : ℝ) : HasDerivAt g 0 s := by
    have ha := ((hasDerivAt_id' s).const_sub t).const_mul (2 : ℝ)
    unfold g
    convert (ha.cos.mul (hp s)).add (ha.sin.mul (hq s)) using 1
    ring
  have h := is_const_of_deriv_eq_zero (f := g) (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa [g] using h

private lemma spin_pair (p q : ℝ → ℝ)
    (hp : ∀ s, HasDerivAt p (q s + q s) s)
    (hq : ∀ s, HasDerivAt q (-(p s + p s)) s) (t : ℝ) :
    p t = Real.cos (2 * t) * p 0 + Real.sin (2 * t) * q 0 ∧
    q t = Real.cos (2 * t) * q 0 - Real.sin (2 * t) * p 0 := by
  refine ⟨spin_solution p q hp hq t, ?_⟩
  have h : ∀ s, HasDerivAt q (-p s + -p s) s := fun s => by
    convert hq s using 1
    ring
  simpa only [mul_neg, sub_eq_add_neg] using
    spin_solution q (fun s => -p s) h (fun s => (hp s).neg) t

private lemma smooth_components {F : Entries → ℝ} (hf : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (plusFn F) ∧ ContDiff ℝ ∞ (crossFn F) := by
  let f : SmoothField := ⟨F, hf⟩
  change ContDiff ℝ ∞ (plusFn f.val) ∧ ContDiff ℝ ∞ (crossFn f.val)
  simp only [plusFn, crossFn, east_flow, north_flow]
  exact ⟨(regular _).sub (regular _), (regular _).add (regular _)⟩

private lemma along_roll {F : Entries → ℝ} (hf : ContDiff ℝ ∞ F) (v : Entries) (s : ℝ) :
    HasDerivAt (fun u => F (roll v u)) (vertical F (roll v s)) s := by
  have h := (contDiff_infty_iff_fderiv.mp hf).1 (roll v s)
  exact h.hasFDerivAt.comp_hasDerivAt s (roll_tangent v s)

private lemma finite_spin {F : Entries → ℝ} (hf : ContDiff ℝ ∞ F) (hs : RadialScalar F)
    (v : Entries) (t : ℝ) :
    plusFn F (roll v t) = Real.cos (2 * t) * plusFn F v + Real.sin (2 * t) * crossFn F v ∧
    crossFn F (roll v t) = Real.cos (2 * t) * crossFn F v - Real.sin (2 * t) * plusFn F v := by
  obtain ⟨hp, hq⟩ := smooth_components hf
  obtain ⟨ha, hb⟩ := smooth_spin_law hf hs
  let p := fun s => plusFn F (roll v s)
  let q := fun s => crossFn F (roll v s)
  have h₁ (s : ℝ) : HasDerivAt p (q s + q s) s := by
    simpa only [ha, Pi.add_apply] using along_roll hp v s
  have h₂ (s : ℝ) : HasDerivAt q (-(p s + p s)) s := by
    simpa only [hb, Pi.neg_apply, Pi.add_apply] using along_roll hq v s
  simpa only [p, q, roll_zero] using spin_pair p q h₁ h₂ t

/-!
## C. Polarization on the sphere
-/

/-- The plus and cross components rotate through twice the tangent angle. -/
lemma sphere_spin_two {f : Direction → ℝ} (hf : SmoothPotential f)
    (v : SkyFrame) (t : ℝ) :
    spherePlus (onFrames f) (rotateFrame v t) =
      Real.cos (2 * t) * spherePlus (onFrames f) v +
      Real.sin (2 * t) * sphereCross (onFrames f) v ∧
    sphereCross (onFrames f) (rotateFrame v t) =
      Real.cos (2 * t) * sphereCross (onFrames f) v -
      Real.sin (2 * t) * spherePlus (onFrames f) v := by
  obtain ⟨F, hF, hs, he⟩ := hf
  rw [he]
  exact finite_spin hF hs v.val t

/-- The polarization amplitude is unchanged by any tangent rotation. -/
lemma sphere_amplitude_invariant {f : Direction → ℝ} (hf : SmoothPotential f)
    (v : SkyFrame) (t : ℝ) :
    sphereAmplitude (spherePlus (onFrames f)) (sphereCross (onFrames f)) (rotateFrame v t) =
      sphereAmplitude (spherePlus (onFrames f)) (sphereCross (onFrames f)) v := by
  obtain ⟨hp, hq⟩ := sphere_spin_two hf v t
  unfold sphereAmplitude
  rw [hp, hq]
  apply congrArg Real.sqrt
  generalize spherePlus (onFrames f) v = x
  generalize sphereCross (onFrames f) v = y
  have h := rotation_dot x y x y (2 * t)
  linarith only [h]

/-- No rotation of the tangent axes at the pole can restore the quarter estimate. -/
lemma rotated_counterexample :
    ∃ f : Direction → ℝ, SmoothPotential f ∧
      (∀ v, |sphereSource (onFrames f) v| ≤ 1) ∧
      (∃ v, sphereSource (onFrames f) v = 1) ∧
      ∀ t, 38 / 143 ≤ sphereAmplitude (spherePlus (onFrames f)) (sphereCross (onFrames f))
        (rotateFrame ⟨pole, pole_frame⟩ t) := by
  obtain ⟨f, hf, hb, he, hp⟩ := sphere_witness
  refine ⟨f, hf, hb, he, fun t => ?_⟩
  rw [sphere_amplitude_invariant hf]
  exact hp

end GeneralRelativity.Bondi.Sky
