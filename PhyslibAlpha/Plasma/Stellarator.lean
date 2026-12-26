/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Topology.DenseEmbedding
import Mathlib.Tactic.Abel

/-!

# Rotational transform of a figure-eight stellarator

Two reflections determine field-line returns in an idealized stellarator cross section.

## i. Overview

Fix a nonzero radius in a circular cross section and measure angles in turns.
In the geometric model of Spitzer's figure eight, the straight segments preserve the
angular coordinate relative to the magnetic axis. Each bend reflects it. Choose the
orientation so that the reflection axes have angles `-α` and `α`, in that order.

We compute the rotation after one circuit and deduce the exact return criterion
for a rational tilt. At irrational tilt a continuous scalar that is carried unchanged
around the circuit must be constant on the entire circle at that radius. The model
prescribes the section maps and makes no assumption about transport between radii.

## ii. Key results

- `circuit_eq` computes the rotational transform in turns modulo one.
- `return_iff` accounts for the common factor of the tilt denominator and four.
- `invariant_eq_const` proves angular uniformity of continuous field-line invariants.

## iii. Table of contents

- A. Geometry of a circuit
- B. Rational returns and irrational invariants

## iv. References

* C. M. Braams and P. E. Stott, Nuclear Fusion, box 2.4, p. 48. [ref: braams_stott_2002]
* L. Spitzer, Jr., The Stellarator Concept. [ref: spitzer1958stellarator]
-/

@[expose] public section

namespace Plasma.Stellarator

/-!

## A. Geometry of a circuit

-/

/-- Reflection of a poloidal angle about the line at angle `α`, in turns. -/
noncomputable def bend (α θ : AddCircle (1 : ℝ)) : AddCircle (1 : ℝ) :=
  (2 : ℕ) • α - θ

/-- The field-line map on a fixed circle after one toroidal circuit. -/
noncomputable def circuit (α θ : AddCircle (1 : ℝ)) : AddCircle (1 : ℝ) :=
  bend α (bend (-α) θ)

/-- The two bends give a rotational transform of four times the tilt. -/
lemma circuit_eq (α θ : AddCircle (1 : ℝ)) : circuit α θ = θ + (4 : ℕ) • α := by
  unfold circuit bend
  abel

/-- Every starting point on the circle has the same angular advance. -/
lemma circuit_iterate (α θ : AddCircle (1 : ℝ)) (n : ℕ) :
    (circuit α)^[n] θ = θ + n • ((4 : ℕ) • α) := by
  rw [show circuit α = (· + (4 : ℕ) • α) from funext (circuit_eq α), add_right_iterate]

/-!

## B. Rational returns and irrational invariants

-/

/-- For rational tilt in lowest terms, a return occurs precisely at multiples
of the denominator divided by its greatest common divisor with four. -/
lemma return_iff (q : ℚ) (θ : AddCircle (1 : ℝ)) (n : ℕ) :
    (circuit (q : ℝ))^[n] θ = θ ↔ q.den / q.den.gcd 4 ∣ n := by
  have hq : addOrderOf ((q : ℝ) : AddCircle (1 : ℝ)) = q.den := by
    simpa only [mul_one] using AddCircle.addOrderOf_coe_rat (p := (1 : ℝ)) (q := q)
  rw [circuit_iterate, add_eq_left, ← addOrderOf_dvd_iff_nsmul_eq_zero,
    addOrderOf_nsmul' _ (by decide : (4 : ℕ) ≠ 0), hq]

/-- At irrational tilt, the angular advances of the field line followed in both
directions are dense in the circle. -/
lemma dense_advance {α : ℝ} (hα : Irrational α) :
    DenseRange (fun n : ℤ => n • ((4 : ℕ) • (α : AddCircle (1 : ℝ)))) := by
  have he : (4 : ℕ) • (α : AddCircle (1 : ℝ)) =
      ((↑(4 : ℕ) * α : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  simp only [he]
  apply (AddCircle.denseRange_zsmul_coe_iff (a := ↑(4 : ℕ) * α) (p := 1)).mpr
  rw [div_one]
  exact hα.natCast_mul (by decide : (4 : ℕ) ≠ 0)

/-- A continuous scalar unchanged by one circuit at irrational tilt is
independent of poloidal angle on the chosen circle. -/
lemma invariant_eq_const {α : ℝ} (hα : Irrational α)
    {f : AddCircle (1 : ℝ) → ℝ} (hf : Continuous f)
    (hinv : ∀ θ, f (circuit α θ) = f θ) : f = fun _ => f 0 := by
  have hp : Function.Periodic f ((4 : ℕ) • (α : AddCircle (1 : ℝ))) := by
    intro θ
    rw [← circuit_eq, hinv]
  exact (dense_advance hα).equalizer hf continuous_const (funext hp.zsmul_eq)

end Plasma.Stellarator
