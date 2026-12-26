/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Bondi.SkyCounterexample
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Great-circle differentiation of electric memory

Relate the polynomial operators to real derivatives along transported frames.

## i. Overview

Each path rotates the radial vector and one tangent vector in their
common plane, leaving the other tangent vector fixed. The moving basis
is parallel along the geodesic. Iterating the derivative in this basis
includes the variation of the frame in the second and higher derivatives.
The functional operators below are used on polynomial restrictions.

## ii. Key results

- `geodesic_plus` computes the plus component by second derivatives.
- `div_realize` relates the two versions of the fourth-order operator.
- `source_attained` certifies unit source norm on the equator.
- `quarter_fails_geodesic` exhibits a potential depending only on direction.

## iii. Table of contents

- A. Moving frames
- B. Great-circle derivatives
- C. Double divergence on functions

## iv. References

* Direct differentiation of the rotations in `SpinTwo`.
-/

@[expose] public section

namespace GeneralRelativity.Bondi.Sky

open MvPolynomial

open Leg

/-!
## A. Moving frames
-/

/-- A polynomial differentiated along a curve of frames. -/
lemma moving_derivative (D : Derivation ℝ Field Field) (γ : ℝ → Entries) (t : ℝ)
    (h : ∀ i, HasDerivAt (fun s => γ s i) (eval (γ t) (D (X i))) t) (p : Field) :
    HasDerivAt (fun s => eval (γ s) p) (eval (γ t) (D p)) t := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C, derivation_C, map_zero]
    exact hasDerivAt_const _ _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X, Derivation.leibniz, smul_eq_mul, map_add]
    convert hp.mul (h i) using 1
    ring

/-- First great circle through the radial vector. -/
noncomputable def alongEast (v : Entries) (t : ℝ) : Entries := fun (a, i) =>
  match a with
  | radial => Real.cos t * v (radial, i) + Real.sin t * v (first, i)
  | first => Real.cos t * v (first, i) - Real.sin t * v (radial, i)
  | second => v (second, i)

/-- Second great circle through the radial vector. -/
noncomputable def alongNorth (v : Entries) (t : ℝ) : Entries := fun (a, i) =>
  match a with
  | radial => Real.cos t * v (radial, i) + Real.sin t * v (second, i)
  | first => v (first, i)
  | second => Real.cos t * v (second, i) - Real.sin t * v (radial, i)

private lemma circle (a b t : ℝ) :
    HasDerivAt (fun s => Real.cos s * a + Real.sin s * b)
      (Real.cos t * b - Real.sin t * a) t := by
  convert ((Real.hasDerivAt_cos t).mul_const a).add ((Real.hasDerivAt_sin t).mul_const b)
    using 1
  ring

private lemma tangent (a b t : ℝ) :
    HasDerivAt (fun s => Real.cos s * b - Real.sin s * a)
      (-(Real.cos t * a + Real.sin t * b)) t := by
  convert ((Real.hasDerivAt_cos t).mul_const b).sub ((Real.hasDerivAt_sin t).mul_const a)
    using 1
  ring

/-!
## B. Great-circle derivatives
-/

private lemma rotated_gram (x y x' y' t : ℝ) :
    (Real.cos t * x + Real.sin t * y) * (Real.cos t * x' + Real.sin t * y') +
    (Real.cos t * y - Real.sin t * x) * (Real.cos t * y' - Real.sin t * x') =
    x * x' + y * y' := by
  calc
    _ = (Real.sin t ^ 2 + Real.cos t ^ 2) * (x * x' + y * y') := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, one_mul]

/-- The first great-circle path stays on the orthonormal frame bundle. -/
lemma alongEast_frame {v : Entries} (h : IsFrame v) (t : ℝ) : IsFrame (alongEast v t) := by
  intro i j
  rw [← h i j]
  simp only [gram, coord, east, north, mkDerivation_X, map_add, map_mul, eval_X, alongEast]
  rw [rotated_gram]

/-- The perpendicular great-circle path also stays on the frame bundle. -/
lemma alongNorth_frame {v : Entries} (h : IsFrame v) (t : ℝ) : IsFrame (alongNorth v t) := by
  intro i j
  rw [← h i j]
  simp only [gram, coord, east, north, mkDerivation_X, map_add, map_mul, eval_X, alongNorth]
  rw [add_right_comm, rotated_gram, add_right_comm]

/-- First rotation is differentiation along an actual parallel frame. -/
lemma alongEast_derivative (v : Entries) (t : ℝ) (p : Field) :
    HasDerivAt (fun s => eval (alongEast v s) p) (eval (alongEast v t) (east p)) t := by
  apply moving_derivative
  rintro ⟨a, i⟩
  cases a <;> simp only [east, mkDerivation_X, map_neg, eval_X, map_zero, alongEast]
  · exact circle _ _ _
  · exact tangent _ _ _
  · exact hasDerivAt_const _ _

/-- Second rotation is differentiation along the perpendicular great circle. -/
lemma alongNorth_derivative (v : Entries) (t : ℝ) (p : Field) :
    HasDerivAt (fun s => eval (alongNorth v s) p) (eval (alongNorth v t) (north p)) t := by
  apply moving_derivative
  rintro ⟨a, i⟩
  cases a <;> simp only [north, mkDerivation_X, map_neg, eval_X, map_zero, alongNorth]
  · exact circle _ _ _
  · exact hasDerivAt_const _ _
  · exact tangent _ _ _

/-- The physical plus component is half the difference of the two geodesic
second derivatives, in particular at frames centered on a pole. -/
lemma geodesic_plus (v : Entries) (p : Field) :
    eval v (plus p) / 2 =
      (deriv (deriv (fun s => eval (alongEast v s) p)) 0 -
        deriv (deriv (fun s => eval (alongNorth v s) p)) 0) / 2 := by
  have he : alongEast v 0 = v := by
    funext ⟨a, i⟩
    cases a <;> simp [alongEast]
  have hn : alongNorth v 0 = v := by
    funext ⟨a, i⟩
    cases a <;> simp [alongNorth]
  rw [funext (fun t => (alongEast_derivative v t p).deriv),
    funext (fun t => (alongNorth_derivative v t p).deriv),
    (alongEast_derivative v 0 (east p)).deriv, (alongNorth_derivative v 0 (north p)).deriv,
    he, hn, plus, map_sub]

/-!
## C. Double divergence on functions
-/

/-- Differentiate a frame function in the first direction. -/
noncomputable def dx (f : Entries → ℝ) (v : Entries) : ℝ :=
  deriv (fun s => f (alongEast v s)) 0

/-- Differentiate a frame function in the second direction. -/
noncomputable def dy (f : Entries → ℝ) (v : Entries) : ℝ :=
  deriv (fun s => f (alongNorth v s)) 0

/-- Evaluation as a function of the frame. -/
noncomputable def realize (p : Field) (v : Entries) : ℝ := eval v p

private lemma dx_realize (p : Field) : dx (realize p) = realize (east p) := by
  funext v
  have he : alongEast v 0 = v := by
    funext ⟨a, i⟩
    cases a <;> simp [alongEast]
  simpa only [he] using! (alongEast_derivative v 0 p).deriv

private lemma dy_realize (p : Field) : dy (realize p) = realize (north p) := by
  funext v
  have hn : alongNorth v 0 = v := by
    funext ⟨a, i⟩
    cases a <;> simp [alongNorth]
  simpa only [hn] using! (alongNorth_derivative v 0 p).deriv

/-- Twice the plus component calculated by successive great-circle derivatives. -/
noncomputable def plusFn (f : Entries → ℝ) := dx (dx f) - dy (dy f)

/-- Twice the cross component calculated by successive great-circle derivatives. -/
noncomputable def crossFn (f : Entries → ℝ) := dx (dy f) + dy (dx f)

/-- Double divergence by successive great-circle derivatives. -/
noncomputable def divFn (p q : Entries → ℝ) := dx (dx p + dy q) + dy (dx q - dy p)

private lemma plus_realize (p : Field) : plusFn (realize p) = realize (plus p) := by
  rw [plusFn, dx_realize, dx_realize, dy_realize, dy_realize]
  funext v
  simp only [Pi.sub_apply, realize, plus, map_sub]

/-- Evaluation commutes with all four differentiations of the electric operator. -/
lemma div_realize (p : Field) :
    divFn (plusFn (realize p)) (crossFn (realize p)) =
      realize (doubleDiv (plus p) (cross p)) := by
  have ha (f g : Field) : realize f + realize g = realize (f + g) := by
    funext v
    simp [realize]
  have hs (f g : Field) : realize f - realize g = realize (f - g) := by
    funext v
    simp [realize]
  simp only [divFn, plus_realize, crossFn, dx_realize, dy_realize, ha, hs, cross, doubleDiv]

/-- The upper bound on the source is attained on the equator. -/
lemma source_attained :
    ∃ v, IsFrame v ∧ divFn (plusFn (realize skyPotential))
      (crossFn (realize skyPotential)) v / 2 = 1 := by
  let v := alongEast pole (Real.pi / 2)
  have h : IsFrame v := alongEast_frame pole_frame _
  refine ⟨v, h, ?_⟩
  rw [div_realize, realize, source_equation h]
  norm_num [skySource, pattern, skyX, skyY, v, alongEast, pole]

/-- The counterexample also holds with ordinary real derivatives. The potential
is a function of the radial vector alone, even though we differentiate on frames. -/
lemma quarter_fails_geodesic :
    ∃ f : Entries → ℝ, (∀ v w : Entries, (∀ i, v (radial, i) = w (radial, i)) → f v = f w) ∧
      (∀ v, IsFrame v → |divFn (plusFn f) (crossFn f) v / 2| ≤ 1) ∧
      1 / 4 < |plusFn f pole / 2| := by
  refine ⟨realize skyPotential, ?_, ?_, ?_⟩
  · intro v w h
    simp only [realize, skyPotential, map_add, map_sub, map_mul, eval_C, mono, coord,
      map_pow, eval_X, h]
  · intro v hv
    rw [div_realize, realize, source_equation hv]
    exact source_bound (disk hv)
  · rw [plus_realize, realize, pole_shear]
    norm_num

end GeneralRelativity.Bondi.Sky
