/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.AdiabaticConfinement
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!

# Gyroaveraging the three-dimensional centre velocity

A quarter-turn quadrature separates the transverse magnetic drifts.

## i. Overview

For the Lorentz convention `v × B`, write the local reciprocal gyrofrequency
as c, the direction as d and the gradient of signed gyrofrequency as g.
The exact turning velocity is quadratic in velocity. Average over opposite
transverse velocities and their quarter turns at fixed parallel velocity.
This eliminates linear and mixed terms and gives an isotropic transverse
second moment, independent of starting phase.

The direction derivative contributes curvature and a term parallel to d.
The strength derivative gives the grad-B drift. This is a frozen phase
average, with no claim that an evolving orbit stays on that circle.

## ii. Key results

- `turning_velocity` identifies the term to average in the exact centre equation.
- `strength_average` derives the coefficient of the strength gradient.
- `gyroaverage_drift` recovers both transverse drift terms.

## iii. Table of contents

- A. Frozen velocity circle
- B. Averaged magnetic drift

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics.
  [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public noncomputable section

namespace Plasma.Gyro

open Matrix

/-!

## A. Frozen velocity circle

-/

/-- Four phase samples with arbitrary initial transverse velocity `p`. -/
def quarterMean (F : Vec → Vec) (a p j : Vec) : Vec :=
  (1 / 4 : ℝ) • (F (a + p) + F (a - p) + F (a + j) + F (a - j))

/-- The exact turning term expressed using the derivative of reciprocal frequency. -/
lemma turning_velocity {b : Vec → Vec} {k : Vec → ℝ} {z : Vec}
    (hb : DifferentiableAt ℝ b z) (hk : DifferentiableAt ℝ k z) (u : Vec) :
    transport b k z u + residual b k z u =
      along (b z) u + u ⨯₃ fderiv ℝ (weight b k) z u := by
  rw [transport, ← parallel_turn hb hk]
  simp only [residual, map_sub, LinearMap.sub_apply]
  abel

/-- Gyroaveraging a turning term eliminates the mixed parallel-transverse terms. -/
lemma mean_turn (D : Vec →L[ℝ] Vec) (a p j : Vec) :
    quarterMean (fun w => w ⨯₃ D w) a p j =
      a ⨯₃ D a + (1 / 2 : ℝ) • (p ⨯₃ D p + j ⨯₃ D j) := by
  simp only [quarterMean, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  module

private lemma resolve_plane {p d : Vec} (hd : d ⬝ᵥ d = 1) (hp : p ⬝ᵥ d = 0) (w : Vec) :
    (p ⬝ᵥ w) • p + ((p ⨯₃ d) ⬝ᵥ w) • (p ⨯₃ d) =
      (p ⬝ᵥ p) • (w - (d ⬝ᵥ w) • d) := by
  have he := cross_cross_eq_smul_sub_smul (p ⨯₃ d) w (p ⨯₃ d)
  rw [cross_dot_cross, hd, hp, mul_one, zero_mul, sub_zero, dotProduct_comm w,
    cross_cross_eq_smul_sub_smul p d w, map_sub, LinearMap.sub_apply,
    map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
    cross_cross_eq_smul_sub_smul', cross_cross_eq_smul_sub_smul', hd, hp,
    one_smul, zero_smul, sub_zero, zero_smul, zero_sub] at he
  rw [← sub_sub_cancel ((p ⬝ᵥ p) • w) (((p ⨯₃ d) ⬝ᵥ w) • (p ⨯₃ d)), ← he]
  module

/-!

## B. Averaged magnetic drift

-/

/-- Drift induced by the gradient of the signed gyrofrequency. -/
def gradB (d g : Vec) (c energy : ℝ) := (energy * c ^ 2) • (d ⨯₃ g)

/-- The strength derivative has an isotropic average even at zero transverse energy. -/
lemma strength_average {p d : Vec} (hd : d ⬝ᵥ d = 1) (hp : p ⬝ᵥ d = 0) (g : Vec) :
    (p ⬝ᵥ g) • (p ⨯₃ d) + ((p ⨯₃ d) ⬝ᵥ g) • ((p ⨯₃ d) ⨯₃ d) =
      (p ⬝ᵥ p) • (g ⨯₃ d) := by
  have he := congrArg (fun w => w ⨯₃ d) (resolve_plane hd hp g)
  simpa only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, cross_self, smul_zero, sub_zero] using he

private lemma transverse_pair {d p : Vec} {L : Vec →L[ℝ] Vec}
    (hp : p ⬝ᵥ d = 0) (hn : ∀ u, d ⬝ᵥ L u = 0) :
    d ⨯₃ (p ⨯₃ L p) = 0 := by
  rw [cross_cross_eq_smul_sub_smul', hn, hp, zero_smul, zero_smul, sub_zero]

/-- Crossing by the unit direction discards only parallel motion. The remaining
phase average is exactly the sum of curvature and grad-B drifts. -/
lemma gyroaverage_drift {b : Vec → Vec} {k : Vec → ℝ} {z p : Vec}
    (hb : DifferentiableAt ℝ b z) (hk : DifferentiableAt ℝ k z)
    (hd : b z ⬝ᵥ b z = 1) (hp : p ⬝ᵥ b z = 0)
    (hn : ∀ u, b z ⬝ᵥ fderiv ℝ b z u = 0) (g : Vec)
    (hg : ∀ w, fderiv ℝ k z w = -(k z ^ 2) * (w ⬝ᵥ g)) (u : Vec) :
    b z ⨯₃ quarterMean (fun w => w ⨯₃ fderiv ℝ (weight b k) z w)
      (along (b z) u) p (p ⨯₃ b z) =
      b z ⨯₃ (bend b k z u + gradB (b z) g (k z) (p ⬝ᵥ p / 2)) := by
  have ht (w : Vec) (hw : w ⬝ᵥ b z = 0) :
      b z ⨯₃ (w ⨯₃ fderiv ℝ (weight b k) z w) =
      (-(k z ^ 2) * (w ⬝ᵥ g)) • (b z ⨯₃ (w ⨯₃ b z)) := by
    change b z ⨯₃ (w ⨯₃ fderiv ℝ (k • b) z w) = _
    rw [(hk.hasFDerivAt.smul hb.hasFDerivAt).fderiv]
    change b z ⨯₃ (w ⨯₃ (k z • fderiv ℝ b z w + fderiv ℝ k z w • b z)) = _
    rw [hg, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
      transverse_pair hw hn, smul_zero, zero_add]
  have hj : (p ⨯₃ b z) ⬝ᵥ b z = 0 := by rw [dotProduct_comm, dot_cross_self]
  have he := congrArg (fun w => b z ⨯₃ w) (strength_average hd hp g)
  simp only [map_add, map_smul] at he
  rw [mean_turn, parallel_turn hb hk]
  simp only [map_add, map_smul, ht p hp, ht _ hj, gradB]
  rw [← cross_anticomm g (b z)]
  simp only [map_neg]
  rw [mul_smul, mul_smul, ← smul_add, he]
  module

end Plasma.Gyro
