/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.CurrentExtrema
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# Ordered cold expansion at fixed electrode voltage
Uniform charge labels give a family with free initial velocity gradient.

## i. Overview

The gap is [0,2]. The label is the signed charge from the midpoint.
Particles accelerate under their own Gauss field until leaving the gap.
The formulas extend beyond the electrodes for calculus. For forward time
every point in the gap comes from an initial label in [-1,1] and the two
electrode velocities are outward or zero.

## ii. Key results

* `motion` verifies Newton's equation in charge coordinates.
* `mass` identifies the label difference with integrated density.
* `voltage` gives the same signed field integral for all expansion rates.

## iii. Table of contents

- A. Particle motion
- B. Charge and current
- C. Electrodes

## iv. References

See CurrentExtrema for the interval balance convention.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Expansion
open Set

/-! ## A. Particle motion -/

/-- Expansion factor with initial velocity slope b. -/
def scale (b t : ℝ) := 1 + b*t + t^2/2

/-- Position of a unit mass label. -/
def path (b a t : ℝ) := 1 + scale b t * a

/-- Lagrangian velocity. -/
def speed (b a t : ℝ) := (b+t)*a

/-- Electric field and inverse charge coordinate. -/
def field (b t x : ℝ) := (x-1)/scale b t

/-- Spatial charge density. -/
def density (b t : ℝ) := 1/scale b t

/-- Conduction current in the positive spatial direction. -/
def current (b t x : ℝ) := density b t * speed b (field b t x) t

variable {b t : ℝ} (hb : b ∈ Icc (0:ℝ) 1)
include hb

lemma positive (t : ℝ) : 0 < scale b t := by
  unfold scale
  nlinarith [sq_nonneg (t+b),mul_nonneg hb.1 (sub_nonneg.mpr hb.2),hb.2]

lemma ordered (t : ℝ) : StrictMono (fun a => path b a t) :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h (positive hb t)) _

lemma label (a t : ℝ) : field b t (path b a t) = a := by
  rw [field,path,add_sub_cancel_left,mul_div_cancel_left₀ _ (positive hb t).ne']

omit hb in
lemma rate (b t : ℝ) : HasDerivAt (scale b) (b+t) t := by
  unfold scale
  convert ((((hasDerivAt_id' t).const_mul b).const_add 1).fun_add
    (((hasDerivAt_id' t).pow 2).div_const 2)) using 1
  simp

lemma motion (a t : ℝ) : HasDerivAt (path b a) (speed b a t) t ∧
    HasDerivAt (speed b a) (field b t (path b a t)) t := by
  rw [label hb]
  refine ⟨((rate b t).mul_const a).const_add 1,?_⟩
  simpa using! (((hasDerivAt_id' t).const_add b).mul_const a)

/-! ## B. Charge and current -/

omit hb in
lemma gauss (b t x : ℝ) : HasDerivAt (field b t) (density b t) x :=
  ((hasDerivAt_id' x).sub_const 1).div_const _

lemma mass (a c t : ℝ) :
    (∫ _ in path b a t..path b c t, density b t) = c-a := by
  rw [intervalIntegral.integral_const,smul_eq_mul,path,path,density]
  have := positive hb t
  field_simp
  ring

lemma discharge (t x : ℝ) :
    HasDerivAt (fun u => field b u x) (-current b t x) t := by
  unfold field
  convert (hasDerivAt_const t (x-1)).div (rate b t) (positive hb t).ne' using 1
  unfold current density speed field
  ring

lemma balance (t x y : ℝ) :
    HasDerivAt (fun u => field b u y - field b u x) (current b t x - current b t y) t := by
  convert (discharge hb t y).fun_sub (discharge hb t x) using 1
  ring

/-! ## C. Electrodes -/

/-- Once a label exits, it cannot return through the same or opposite electrode. -/
lemma noReturn {u a : ℝ} (hu : 0 ≤ u) (hut : u ≤ t)
    (inside : path b a t ∈ Icc 0 2) : path b a u ∈ Icc 0 2 := by
  have m : scale b u ≤ scale b t := by
    unfold scale
    nlinarith [mul_nonneg hb.1 (sub_nonneg.mpr hut)]
  unfold path at *
  rcases le_total 0 a with l | l
  · exact ⟨by linarith [mul_nonneg (positive hb u).le l],
      (add_le_add_right (mul_le_mul_of_nonneg_right m l) _).trans inside.2⟩
  · exact ⟨inside.1.trans (add_le_add_right (mul_le_mul_of_nonpos_right m l) _),
      by linarith [mul_nonpos_of_nonneg_of_nonpos (positive hb u).le l]⟩

lemma origin (ht : 0 ≤ t) {x : ℝ} (hx : x ∈ Icc 0 2) :
    ∃ a ∈ Icc (-1:ℝ) 1, path b a 0 = 1+a ∧ path b a t = x := by
  have m : 1 ≤ scale b t := by
    unfold scale
    linarith [mul_nonneg hb.1 ht,sq_nonneg t]
  refine ⟨field b t x,⟨?_,?_⟩,by simp [path,scale],?_⟩
  · exact (le_div_iff₀ (positive hb t)).mpr (by linarith [hx.1])
  · exact (div_le_iff₀ (positive hb t)).mpr (by linarith [hx.2])
  · rw [path,field,mul_div_cancel₀ _ (positive hb t).ne']
    ring

lemma outward (ht : 0 ≤ t) :
    speed b (field b t 0) t ≤ 0 ∧ 0 ≤ speed b (field b t 2) t := by
  have r := add_nonneg hb.1 ht
  exact ⟨mul_nonpos_of_nonneg_of_nonpos r
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (positive hb t).le),
    mul_nonneg r (div_nonneg (by norm_num) (positive hb t).le)⟩

omit hb in
lemma voltage (b t : ℝ) : (∫ x in (0:ℝ)..2, field b t x) = 0 := by
  let F := fun x : ℝ => (x-1)^2 / 2 / scale b t
  have df (x : ℝ) : HasDerivAt F (field b t x) x := by
    convert (((((hasDerivAt_id' x).sub_const 1).pow 2).div_const 2).div_const
      (scale b t)) using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    unfold field
    ring
  have cf : Continuous (field b t) :=
    continuous_iff_continuousAt.mpr fun x => (gauss b t x).continuousAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => df x)
    (cf.intervalIntegrable _ _)]
  unfold F
  ring

end TwoStream.Expansion
