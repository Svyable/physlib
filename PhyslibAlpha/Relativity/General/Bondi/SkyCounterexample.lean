/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Bondi.SkyResponse
public import Mathlib.Tactic.FinCases

/-!
# Failure of the quarter memory estimate on the sphere

Construct a nonaxisymmetric polynomial potential and bound its source everywhere.

## i. Overview

Write x and y for the first two Cartesian coordinates of a unit direction.
The source is a cubic in (x² - y²)(4 - 3(x² + y²)). The potential is a
polynomial of degree twelve, so there is no singularity at either pole.
Dividing the doubled components and their double divergence by two gives
the trace-free Hessian normalization. A single component at the north pole
already exceeds the proposed bound on the polarization amplitude.

## ii. Key results

- `source_equation` identifies the source by differentiation.
- `pole_shear` gives the exact value 38/143.
- `quarter_fails` refutes a universal factor 1/4.

## iii. Table of contents

- A. Uniform source bound
- B. Electric potential
- C. North pole and counterexample

## iv. References

* Direct calculation using the electric operator in `SpinTwo`.
-/

@[expose] public section

namespace GeneralRelativity.Bondi.Sky

open MvPolynomial

open Leg

/-!
## A. Uniform source bound
-/

/-- The two-coordinate polynomial generating the angular pattern. -/
noncomputable def pattern (x y : ℝ) : ℝ :=
  (x ^ 2 - y ^ 2) * (4 - 3 * (x ^ 2 + y ^ 2))

/-- Scalar source with both second and sixth azimuthal harmonics. -/
noncomputable def skySource (x y : ℝ) : ℝ :=
  (3 * pattern x y - pattern x y ^ 3) / 2

/-- A uniform bound on the closed disk, including both poles and the equator. -/
lemma source_bound {x y : ℝ} (h : x ^ 2 + y ^ 2 ≤ 1) : |skySource x y| ≤ 1 := by
  let u := pattern x y
  have hw : 0 ≤ 4 - 3 * (x ^ 2 + y ^ 2) := by linarith
  have ha : |u| ≤ 2 := by
    change |(x ^ 2 - y ^ 2) * (4 - 3 * (x ^ 2 + y ^ 2))| ≤ 2
    rw [abs_mul, abs_of_nonneg hw]
    have hu : |x ^ 2 - y ^ 2| ≤ x ^ 2 + y ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
    apply (mul_le_mul_of_nonneg_right hu hw).trans
    nlinarith [sq_nonneg (3 * (x ^ 2 + y ^ 2) - 2)]
  obtain ⟨hl, hr⟩ := abs_le.mp ha
  change |(3 * u - u ^ 3) / 2| ≤ 1
  rw [abs_le]
  constructor
  · linarith only [mul_nonneg (sq_nonneg (u + 1)) (sub_nonneg.mpr hr)]
  · linarith only [mul_nonneg (sq_nonneg (u - 1)) (show 0 ≤ u + 2 by linarith)]

/-!
## B. Electric potential
-/

/-- A degree twelve electric potential, grouped into differences under x-y exchange.
The coefficients are obtained by solving the triangular recurrence from the top down. -/
noncomputable def skyPotential : Field :=
  C (19 / 143) * (mono 2 0 - mono 0 2) +
  C (-575 / 24024) * (mono 4 0 - mono 0 4) +
  C (223 / 75075) * (mono 6 0 - mono 0 6) +
  C (177 / 5005) * (mono 4 2 - mono 2 4) +
  C (1107 / 140140) * (mono 8 0 - mono 0 8) +
  C (-339 / 10010) * (mono 6 2 - mono 2 6) +
  C (-29 / 5005) * (mono 10 0 - mono 0 10) +
  C (41 / 5005) * (mono 8 2 - mono 2 8) +
  C (2 / 143) * (mono 6 4 - mono 4 6) +
  C (9 / 8008) * (mono 12 0 - mono 0 12) +
  C (-27 / 8008) * (mono 8 4 - mono 4 8)

private lemma scalar_mono (a b : ℕ) : turn (mono a b) = 0 := by
  simp [turn, mono, coord, Derivation.leibniz, Derivation.leibniz_pow, mkDerivation_X]

/-- The potential is a scalar under rotations of the tangent basis. -/
lemma sky_scalar : turn skyPotential = 0 := by
  have ht (r : ℝ) (p : Field) : turn (C r * p) = C r * turn p := by
    rw [Derivation.leibniz, derivation_C, smul_eq_mul, smul_zero, add_zero]
  simp only [skyPotential, map_add, map_sub, ht, scalar_mono, sub_zero, mul_zero, add_zero]

set_option maxHeartbeats 2400000 in
/-- The double divergence equals the specified source in every orthonormal frame. -/
lemma source_equation {v : Entries} (h : IsFrame v) :
    eval v (doubleDiv (plus skyPotential) (cross skyPotential)) / 2 =
      skySource (skyX v) (skyY v) := by
  rw [electric_divergence sky_scalar]
  change response v skyPotential / 2 = _
  simp only [skyPotential, response_add, response_coeff, response_sub, response_mono h]
  norm_num [radialLap, skySource, pattern]
  ring

/-!
## C. North pole and counterexample
-/

/-- The north pole with tangent basis pointing along the x and y axes. -/
def pole : Entries := fun (a, i) =>
  match a with
  | radial => if i = 2 then 1 else 0
  | first => if i = 0 then 1 else 0
  | second => if i = 1 then 1 else 0

/-- The chosen frame is orthonormal. -/
lemma pole_frame : IsFrame pole := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [gram, coord, east, north, mkDerivation_X, pole]

private lemma pole_mono (a b : ℕ) :
    eval pole (plus (mono a b)) =
      a * ((a - 1 : ℕ) : ℝ) * 0 ^ (a - 2) * 0 ^ b -
      b * ((b - 1 : ℕ) : ℝ) * 0 ^ (b - 2) * 0 ^ a := by
  simp only [plus, mono, Derivation.leibniz, smul_eq_mul, map_add, Derivation.leibniz_pow,
    nsmul_eq_mul, Derivation.map_natCast, Nat.sub_sub, coord, east, north, mkDerivation_X]
  norm_num [pole]
  ring

/-- A component larger than a quarter, in the same normalization as the source. -/
lemma pole_shear : eval pole (plus skyPotential) / 2 = 38 / 143 := by
  have ha (p q : Field) : plus (p + q) = plus p + plus q := by
    simp only [plus, map_add]
    abel
  have hs (p q : Field) : plus (p - q) = plus p - plus q := by
    simp only [plus, map_sub]
    abel
  have hr (r : ℝ) (p : Field) : plus (C r * p) = C r * plus p := by
    simp only [plus, Derivation.leibniz, derivation_C, smul_eq_mul, mul_zero, add_zero]
    ring
  simp only [skyPotential, ha, hr, hs, map_add, map_sub, map_mul, eval_C, pole_mono]
  norm_num

/-- The axisymmetric quarter estimate fails on the sphere, even in the electric sector.
We use twice the shear and twice the source throughout. -/
lemma quarter_fails :
    ∃ (p : Field) (w : Entries), turn p = 0 ∧ IsFrame w ∧
      (∀ v : Entries, IsFrame v → |eval v (doubleDiv (plus p) (cross p)) / 2| ≤ 1) ∧
      1 / 4 < |eval w (plus p) / 2| := by
  refine ⟨skyPotential, pole, sky_scalar, pole_frame, fun v hv => ?_, ?_⟩
  · rw [source_equation hv]
    exact source_bound (disk hv)
  · rw [pole_shear]
    norm_num

end GeneralRelativity.Bondi.Sky
