/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.FieldZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Ballistic motion of a regular field zero
Expanding planar solutions allow arbitrarily small drift to produce fixed displacement.

## i. Overview

These fields solve the local moment laws on the whole spatial line with
zero total current. The density is spatially constant and the velocity
is affine in position. A spatially uniform pressure is allowed.
The example tests inference from local balance laws alone. It imposes
neither fixed electrode fields nor the singular cold turning geometry.

## ii. Key results

* `solution` verifies the balance equations for all differentiable observers.
* `drift` gives arbitrarily small initial velocities with a fixed later displacement.

## iii. Table of contents

- A. Expanding planar fields
- B. Balance laws
- C. Failure of a universal restoring law

## iv. References

The observer identities are stated in FieldZero.
-/

@[expose] public section
noncomputable section
namespace TwoStream.FieldZero.Ballistic
open Set VirtualCathode.Stability

/-! ## A. Expanding planar fields -/

/-- Expansion factor in normalized time. -/
def scale (t : ℝ) := 1 + t^2/2

/-- Density of the expanding sheet per unit length. -/
def density (t : ℝ) := 1 / scale t

/-- The position selected by the initial velocity V. -/
def center (V t : ℝ) := 1/2 + V*t

/-- Gauss field with zero at the moving center. -/
def field (V t x : ℝ) := (x-center V t) / scale t

/-- Affine mean velocity. -/
def bulk (V t x : ℝ) := V + t * field V t x

/-- The pressure term is spatially constant and scales as the cube of density. -/
def model (V σ : ℝ) : Fields where
  E := field V
  ρ := fun t _ => density t
  J := fun t x => density t * bulk V t x
  P := fun t x => density t * bulk V t x ^ 2 + σ * density t ^ 3
  I := fun _ => 0

variable (V σ t x : ℝ)

lemma pos : 0 < scale t := by unfold scale; positivity

lemma ds : HasDerivAt scale t t := by
  unfold scale
  convert (((hasDerivAt_id' t).pow 2).div_const 2).const_add 1 using 1
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
  ring

lemma dn : HasDerivAt density (-t * density t ^ 2) t := by
  unfold density
  convert (hasDerivAt_const t 1).div (ds t) (pos t).ne' using 1
  rw [div_pow]
  ring

lemma dc : HasDerivAt (center V) V t := by
  unfold center
  simpa using (((hasDerivAt_id' t).const_mul V).const_add (1/2))

lemma gauss : HasDerivAt (field V t) (density t) x :=
  ((hasDerivAt_id' x).sub_const (center V t)).div_const _

lemma du : HasDerivAt (bulk V t) (t*density t) x :=
  ((gauss V t x).const_mul t).const_add V

lemma dj : HasDerivAt ((model V σ).J t) (density t * (t*density t)) x :=
  (du V t x).const_mul (density t)

lemma dp : HasDerivAt ((model V σ).P t)
    (density t * (2*bulk V t x*(t*density t))) x := by
  simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using!
    ((((du V t x).pow 2).const_mul (density t)).add_const (σ*density t^3))

/-! ## B. Balance laws -/

lemma along {q : ℝ → ℝ} {v : ℝ} (h : HasDerivAt q v t) :
    HasDerivAt (fun u => field V u (q u)) ((v-bulk V t (q t))*density t) t := by
  have hs := pos t
  unfold field
  convert (h.fun_sub (dc V t)).div (ds t) hs.ne' using 1
  unfold bulk field density
  field_simp
  ring

/-- The ambient velocity changes along the observer through acceleration and shear. -/
lemma bulkRate {q : ℝ → ℝ} {v : ℝ} (h : HasDerivAt q v t) :
    HasDerivAt (fun u => bulk V u (q u))
      (field V t (q t) + t*((v-bulk V t (q t))*density t)) t := by
  simpa only [one_mul] using! (((hasDerivAt_id' t).mul (along V t h)).const_add V)

lemma solution : Track (model V σ) (center V) where
  drive := differentiable_const _
  gauss := gauss V
  field := by
    intro q v u h
    convert along V u h using 1
    · rfl
    change 0 - density u * bulk V u (q u) + v*density u = _
    ring
  charge := by
    intro q v u h
    rw [(dj V σ u (q u)).deriv]
    have hn : HasDerivAt ((model V σ).ρ u) 0 (q u) := hasDerivAt_const _ _
    rw [hn.deriv]
    convert dn u using 1
    · rfl
    ring
  momentum := by
    intro q v u h
    rw [(dp V σ u (q u)).deriv, (dj V σ u (q u)).deriv]
    convert (dn u).mul (bulkRate V u h) using 1
    · rfl
    change density u * field V u (q u) - _ + _ = _
    ring
  gradients := fun u => ⟨differentiable_const _, fun y => (dj V σ u y).differentiableAt,
    fun y => (dp V σ u y).differentiableAt⟩
  smooth := fun u => (dc V u).differentiableAt
  zero := by intro u; simp [model, field]
  positive := fun u => div_pos one_pos (pos u)

/-! ## C. Failure of a universal restoring law -/

/-- The zero is unique at every time, so the moving track cannot be
replaced by a different stationary selection of roots. -/
lemma unique : (model V σ).E t x = 0 ↔ x = center V t := by
  simp [model, field, (pos t).ne', sub_eq_zero]

lemma noDamping (hV : V ≠ 0) :
    residual (model V σ) (1/2) (center V) 0 ≠ 0 := by
  have he : deriv (center V) = fun _ => V := funext fun u => (dc V u).deriv
  have h := (solution V σ).acceleration 0
  rw [he] at h
  have z := h.unique (hasDerivAt_const _ _)
  unfold residual
  rw [he, show center V 0 = 1/2 by simp [center], show imbalance (1/2) (1/2) = 0 by
    norm_num [imbalance]]
  rw [show center V 0 = 1/2 by simp [center], neg_div] at z
  exact by intro e; apply hV; linarith

/-- At any positive initial speed tolerance a regular zero starting at
the midpoint reaches three quarters of the gap while remaining interior. -/
lemma drift (σ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ V T : ℝ, Track (model V σ) (center V) ∧ center V 0 = 1/2 ∧
      0 < deriv (center V) 0 ∧ deriv (center V) 0 < δ ∧ 0 < T ∧
      (∀ u ∈ Icc 0 T, center V u ∈ Ioo (0:ℝ) 1) ∧ center V T = 3/4 := by
  let v := δ/2
  let T := 1/(4*v)
  have hv : 0 < v := half_pos hδ
  have e : v*T = 1/4 := by unfold T; field_simp
  refine ⟨v,T,solution v σ,by simp [center],?_,?_,by unfold T; positivity,?_,?_⟩
  · rw [(dc v 0).deriv]
    exact hv
  · rw [(dc v 0).deriv]
    exact half_lt_self hδ
  · intro u hu
    unfold center
    constructor <;> linarith [mul_nonneg hv.le hu.1, mul_le_mul_of_nonneg_left hu.2 hv.le]
  · unfold center
    linarith

end TwoStream.FieldZero.Ballistic
