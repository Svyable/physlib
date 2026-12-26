/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!

# First order magnetic moment correction in a moving frame

An explicit angular primitive removes the fast rotation from the moment estimate.

## i. Overview

Use a right handed orthonormal frame with third axis along the static magnetic
field. Write u, v, w for velocity components and B for field strength. In the
first two directions the derivative of the unit field has matrix entries i,j,k,l.
Its derivative along the third direction has components r,s. The transverse
logarithmic derivatives of B are p,q. Solenoidality fixes the parallel logarithmic
derivative to minus the trace. The frame may spin at rate τ.

The input consists of these moving frame equations along a trajectory. The proof
works without symmetry or closed field lines. It requires derivative bounds for
the slow coefficients to give a small error on a prescribed time interval.
It does not give a uniform estimate over infinite time.

## ii. Key results

- `ClassicalMechanics.GyroAverage.corrected_rate` cancels the fast angular terms.
- `ClassicalMechanics.GyroAverage.variation` bounds the uncorrected moment error.

## iii. Table of contents

- A. Angular primitive
- B. Finite time control

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition,
  charged particle motion. [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.GyroAverage

open Set

/-!

## A. Angular primitive

-/

/-- Moment per unit mass. -/
def moment (u v B : ℝ) : ℝ := (u * u + v * v) / 2 / B

/-- A primitive involving the first and second angular harmonics. -/
def correction (a b c d u v : ℝ) : ℝ :=
  b * (u * u - v * v) - a * (u * v) + d * u - c * v

/-- Slow derivative of the primitive with the cyclotron rotation removed. -/
def remainder (a b c d u v da db dc dd f h : ℝ) : ℝ :=
  db * (u * u - v * v) + b * (2 * u * f - 2 * v * h) -
  (da * (u * v) + a * (f * v + u * h)) + (dd * u + d * f) - (dc * v + c * h)

/-- Pointwise kinematic relations in the moving frame, together with the four
coefficients of the angular primitive. The last relation is the field strength rate. -/
def Frame (a b c d u v B f h m : ℝ) : Prop :=
  ∃ w i j k l r s p q τ : ℝ,
    a = w * (i - l) / (2 * B ^ 2) ∧ b = w * (j + k) / (4 * B ^ 2) ∧
    c = (w ^ 2 * r + (u * u + v * v) / 2 * p) / B ^ 2 ∧
    d = (w ^ 2 * s + (u * u + v * v) / 2 * q) / B ^ 2 ∧
    f = τ * v - w * (i * u + j * v + r * w) ∧
    h = -τ * u - w * (k * u + l * v + s * w) ∧
    m = B * (p * u + q * v - (i + l) * w)

private lemma cancel {a b c d u v B f h m : ℝ}
    (hp : 0 < B) (hf : Frame a b c d u v B f h m) :
    ((u * f + v * h) * B - (u * u + v * v) / 2 * m) / B ^ 2 +
      B * (a * (u * u - v * v) + 4 * b * u * v + c * u + d * v) = 0 := by
  obtain ⟨w, i, j, k, l, r, s, p, q, τ, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hf
  field_simp
  ring

variable {a b c d u v B : ℝ → ℝ} {α t : ℝ}

/-- The derivative of scaled moment plus the correction contains no fast frequency. -/
lemma corrected_rate {da db dc dd f h m : ℝ}
    (hp : 0 < B t) (hf : Frame (a t) (b t) (c t) (d t) (u t) (v t) (B t) f h m)
    (hu : HasDerivAt u (α * B t * v t + f) t) (hv : HasDerivAt v (-α * B t * u t + h) t)
    (hm : HasDerivAt B m t) (ha : HasDerivAt a da t) (hb : HasDerivAt b db t)
    (hc : HasDerivAt c dc t) (hd : HasDerivAt d dd t) :
    HasDerivAt (fun x => α * moment (u x) (v x) (B x) +
      correction (a x) (b x) (c x) (d x) (u x) (v x))
      (remainder (a t) (b t) (c t) (d t) (u t) (v t) da db dc dd f h) t := by
  have he := (((hu.mul hu).add (hv.mul hv)).div_const 2).div hm hp.ne'
  have hx := (((hb.mul ((hu.mul hu).sub (hv.mul hv))).sub
    (ha.mul (hu.mul hv))).add (hd.mul hu)).sub (hc.mul hv)
  refine ((he.const_mul α).add hx).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, remainder]
  linear_combination α * cancel hp hf

/-!

## B. Finite time control

-/

/-- The scaled error costs two endpoint corrections plus the accumulated slow rate. -/
lemma variation {x y K L : ℝ} (hxy : x ≤ y) (hα : 0 < α)
    (hk : ∀ t ∈ Icc x y, |correction (a t) (b t) (c t) (d t) (u t) (v t)| ≤ K)
    (horbit : ∀ t ∈ Icc x y, ∃ da db dc dd f h m : ℝ, 0 < B t ∧
      Frame (a t) (b t) (c t) (d t) (u t) (v t) (B t) f h m ∧
      HasDerivAt u (α * B t * v t + f) t ∧ HasDerivAt v (-α * B t * u t + h) t ∧
      HasDerivAt B m t ∧ HasDerivAt a da t ∧ HasDerivAt b db t ∧
      HasDerivAt c dc t ∧ HasDerivAt d dd t ∧
      |remainder (a t) (b t) (c t) (d t) (u t) (v t) da db dc dd f h| ≤ L) :
    |moment (u y) (v y) (B y) - moment (u x) (v x) (B x)| ≤ (2 * K + L * (y - x)) / α := by
  let F (t : ℝ) := α * moment (u t) (v t) (B t) +
    correction (a t) (b t) (c t) (d t) (u t) (v t)
  have hF (t : ℝ) (ht : t ∈ Icc x y) : HasDerivAt F (deriv F t) t ∧ |deriv F t| ≤ L := by
    obtain ⟨_, _, _, _, _, _, _, hp, hf, hu, hv, hm, ha, hb, hc, hd, hl⟩ := horbit t ht
    have he : HasDerivAt F _ t := corrected_rate hp hf hu hv hm ha hb hc hd
    rw [he.deriv]
    exact ⟨he, hl⟩
  have hx := abs_le.mp (hk x (left_mem_Icc.mpr hxy))
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
    exact div_nonneg (by linarith) hα.le
  have hy := abs_le.mp (hk y (right_mem_Icc.mpr hlt.le))
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope F (deriv F) hlt
    (fun t ht => (hF t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (hF t (Ioo_subset_Icc_self ht)).1)
  have hl := (hF z (Ioo_subset_Icc_self hz)).2
  rw [he, abs_div, abs_of_pos (sub_pos.mpr hlt), div_le_iff₀ (sub_pos.mpr hlt),
    abs_le] at hl
  unfold F at hl
  rw [le_div_iff₀ hα, ← abs_of_pos hα, ← abs_mul, abs_le]
  constructor <;> linarith

end ClassicalMechanics.GyroAverage
