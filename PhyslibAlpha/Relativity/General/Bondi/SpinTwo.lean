/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

/-!
# Spin two on the round sphere

Compute the electric and magnetic double divergences in a moving frame.

## i. Overview

Take the columns of a frame to be the radial vector and two tangent unit
vectors. The first two rotations follow great circles and parallel transport
the tangent basis. The third rotates that basis at fixed sky position.
We differentiate polynomials of the nine entries before evaluation. The
identities even hold in the free polynomial algebra, without imposing the
orthogonality relations. A scalar potential is invariant under the third
rotation. Both shear components are doubled to keep the formulas integral.

## ii. Key results

- `spin_law` derives the weight two transformation of the shear.
- `electric_divergence` gives the shifted bi-Laplacian.
- `magnetic_divergence` shows the rotated shear is invisible to this scalar.

## iii. Table of contents

- A. Frame rotations
- B. Trace-free Hessian
- C. Double divergence

## iv. References

* Flanagan and Nichols, arXiv:1510.03386, equations (2.24) and (4.3).
-/

@[expose] public section

namespace GeneralRelativity.Bondi.Sky

open MvPolynomial

/-!
## A. Frame rotations
-/

/-- Radial, first tangent and second tangent column labels. -/
inductive Leg where
  | radial
  | first
  | second

open Leg

/-- Coordinate polynomials on three ordered vectors in Euclidean three-space. -/
abbrev Field := MvPolynomial (Leg × Fin 3) ℝ

/-- First horizontal derivative. -/
noncomputable def east : Derivation ℝ Field Field :=
  mkDerivation ℝ fun (a, i) => match a with
    | radial => X (first, i)
    | first => -X (radial, i)
    | second => 0

/-- Second horizontal derivative. -/
noncomputable def north : Derivation ℝ Field Field :=
  mkDerivation ℝ fun (a, i) => match a with
    | radial => X (second, i)
    | first => 0
    | second => -X (radial, i)

/-- Infinitesimal rotation of the tangent basis. -/
noncomputable def turn : Derivation ℝ Field Field :=
  mkDerivation ℝ fun (a, i) => match a with
    | radial => 0
    | first => X (second, i)
    | second => -X (first, i)

/-- The unit curvature term in the commutator of horizontal derivatives. -/
lemma horizontal (f : Field) : east (north f) - north (east f) = turn f := by
  have h : ⁅east, north⁆ = turn := by
    apply derivation_ext
    rintro ⟨a, i⟩
    cases a <;> simp [Derivation.commutator_apply, east, north, turn, mkDerivation_X]
  rw [← Derivation.commutator_apply, h]

private lemma rotate_east (f : Field) : turn (east f) = north f + east (turn f) := by
  have h : ⁅turn, east⁆ = north := by
    apply derivation_ext
    rintro ⟨a, i⟩
    cases a <;> simp [Derivation.commutator_apply, east, north, turn, mkDerivation_X]
  exact sub_eq_iff_eq_add.mp ((Derivation.commutator_apply f).symm.trans
    (congrArg (fun D : Derivation ℝ Field Field => D f) h))

private lemma rotate_north (f : Field) : turn (north f) = -east f + north (turn f) := by
  have h : ⁅north, turn⁆ = east := by
    apply derivation_ext
    rintro ⟨a, i⟩
    cases a <;> simp [Derivation.commutator_apply, east, north, turn, mkDerivation_X]
  rw [← h, Derivation.commutator_apply]
  abel

/-!
## B. Trace-free Hessian
-/

/-- Laplace-Beltrami operator on a scalar. -/
noncomputable def lap (f : Field) : Field := east (east f) + north (north f)

/-- Twice the plus component of the trace-free angular Hessian. -/
noncomputable def plus (f : Field) : Field := east (east f) - north (north f)

/-- Twice the cross component of the trace-free angular Hessian. -/
noncomputable def cross (f : Field) : Field := east (north f) + north (east f)

variable {f : Field}

/-- The two components rotate at twice the angular speed of the frame. -/
lemma spin_law (h : turn f = 0) :
    turn (plus f) = cross f + cross f ∧ turn (cross f) = -(plus f + plus f) := by
  simp only [plus, cross, map_add, map_sub, rotate_east, rotate_north, h, map_zero, map_neg]
  constructor <;> abel

private lemma gradient (h : turn f = 0) :
    east (plus f) + north (cross f) = east (lap f + f + f) ∧
    east (cross f) - north (plus f) = north (lap f + f + f) := by
  have he := horizontal (east f)
  have hn := horizontal (north f)
  rw [rotate_east, h, map_zero, add_zero] at he
  rw [rotate_north, h, map_zero, map_neg, add_zero] at hn
  have hh := sub_eq_zero.mp ((horizontal f).trans h)
  simp only [plus, cross, lap, map_add, map_sub]
  constructor
  · rw [sub_eq_iff_eq_add.mp hn, hh]
    abel
  · rw [hh, sub_eq_iff_eq_add.mp he]
    abel

/-!
## C. Double divergence
-/

/-- Double divergence of a trace-free tensor with components p and q. -/
noncomputable def doubleDiv (p q : Field) : Field :=
  east (east p + north q) + north (east q - north p)

/-- Twice the electric source is the Laplacian followed by its curvature shift. -/
lemma electric_divergence (h : turn f = 0) :
    doubleDiv (plus f) (cross f) = lap (lap f) + lap f + lap f := by
  rw [doubleDiv, (gradient h).1, (gradient h).2]
  simp only [lap, map_add]
  abel

/-- The magnetic potential contributes no double divergence. -/
lemma magnetic_divergence (h : turn f = 0) :
    doubleDiv (-(cross f)) (plus f) = 0 := by
  have ht : turn (lap f + f + f) = 0 := by
    simp only [lap, map_add, rotate_east, rotate_north, h, map_zero, map_neg]
    abel
  rw [doubleDiv, map_neg, map_neg, sub_neg_eq_add,
    show -east (cross f) + north (plus f) = -(east (cross f) - north (plus f)) by abel,
    (gradient h).1, (gradient h).2, map_neg, sub_eq_zero.mp ((horizontal _).trans ht)]
  abel

end GeneralRelativity.Bondi.Sky
