/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Bondi.SkyPolynomial
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Evaluating electric sources on the sphere

Compute the shifted bi-Laplacian on any orthonormal frame.

## i. Overview

Row orthogonality removes the mixed term in the recurrence. Its coefficient
is an invariant of the frame rotations, so the same reduction can be used
at the second differentiation. No division by a trigonometric function is
required at either pole.

## ii. Key results

- `disk` bounds the projection of the sky direction.
- `response_mono` evaluates the fourth-order operator.

## iii. Table of contents

- A. Orthonormal frames
- B. Scalar response

## iv. References

* Direct consequence of the recurrence in `SkyPolynomial`.
-/

@[expose] public section

namespace GeneralRelativity.Bondi.Sky

open MvPolynomial

open Leg

/-!
## A. Orthonormal frames
-/

/-- The entries of three vectors in Euclidean space. -/
abbrev Entries := Leg × Fin 3 → ℝ

/-- Orthogonal rows give an orthonormal frame. We allow either orientation. -/
def IsFrame (v : Entries) : Prop :=
  ∀ i j, eval v (gram i j) = if i = j then 1 else 0

/-- Read the x coordinate of a sky direction. -/
noncomputable def skyX (v : Entries) : ℝ := v (radial, 0)

/-- Read the y coordinate of a sky direction. -/
noncomputable def skyY (v : Entries) : ℝ := v (radial, 1)

/-- Bessel's inequality for the first two components of the radial vector. -/
lemma disk {v : Entries} (h : IsFrame v) : skyX v ^ 2 + skyY v ^ 2 ≤ 1 := by
  have ha := h 0 0
  have hb := h 1 1
  have hc := h 0 1
  norm_num [gram, coord, east, north, mkDerivation_X] at ha hb hc
  let x := skyX v
  let y := skyY v
  have hu : 0 ≤ (1 - x ^ 2 - y ^ 2) ^ 2 +
      (x * v (first, 0) + y * v (first, 1)) ^ 2 +
      (x * v (second, 0) + y * v (second, 1)) ^ 2 := by positivity
  dsimp only [x, y, skyX, skyY] at hu
  unfold skyX skyY
  linarith only [hu, congrArg (fun r => v (radial, 0) ^ 2 * r) ha,
    congrArg (fun r => v (radial, 1) ^ 2 * r) hb,
    congrArg (fun r => v (radial, 0) * v (radial, 1) * r) hc]

/-!
## B. Scalar response
-/

/-- Spherical Laplacian of one monomial evaluated at the indicated point. -/
noncomputable def radialLap (x y : ℝ) (a b : ℕ) : ℝ :=
  a * (a - 1 : ℝ) * (x ^ (a - 2) * y ^ b) +
  b * (b - 1 : ℝ) * (x ^ a * y ^ (b - 2)) -
  ((a : ℝ) + b) * (a + b + 1 : ℝ) * (x ^ a * y ^ b)

/-- Twice the scalar electric source. -/
noncomputable def response (v : Entries) (p : Field) : ℝ :=
  eval v (lap (lap p) + lap p + lap p)

/-- The response is additive. -/
lemma response_add (v : Entries) (p q : Field) :
    response v (p + q) = response v p + response v q := by
  simp only [response, lap_add, map_add]
  ring

/-- The response commutes with subtraction. -/
lemma response_sub (v : Entries) (p q : Field) :
    response v (p - q) = response v p - response v q := by
  simp only [response, lap_sub, map_add, map_sub]
  ring

/-- Scaling a potential scales the source. -/
lemma response_coeff (v : Entries) (r : ℝ) (p : Field) :
    response v (C r * p) = r * response v p := by
  simp only [response, lap_coeff, map_add, map_mul, eval_C]
  ring

private lemma single {v : Entries} (h : IsFrame v) (a b : ℕ) :
    eval v (lap (mono a b)) = radialLap (skyX v) (skyY v) a b := by
  rw [lap_mono]
  simp only [map_add, map_sub, map_mul, eval_C, h 0 0, h 1 1, h 0 1]
  norm_num [mono, coord, radialLap, skyX, skyY]

/-- Numerical recurrence for twice the electric source on an orthonormal frame. -/
lemma response_mono {v : Entries} (h : IsFrame v) (a b : ℕ) :
    response v (mono a b) =
      a * (a - 1 : ℝ) * radialLap (skyX v) (skyY v) (a - 2) b +
      b * (b - 1 : ℝ) * radialLap (skyX v) (skyY v) a (b - 2) -
      (((a : ℝ) + b) * (a + b + 1 : ℝ) - 2) * radialLap (skyX v) (skyY v) a b := by
  unfold response
  have hh := congrArg (fun p => eval v (lap p)) (lap_mono a b)
  simp only [lap_add, lap_sub, lap_coeff, lap_gram] at hh
  simp only [map_add, map_sub, map_mul, eval_C, h 0 0, h 0 1, h 1 1, single h] at hh
  rw [map_add, map_add, hh, single h]
  norm_num
  ring

end GeneralRelativity.Bondi.Sky
