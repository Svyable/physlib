/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!

# Hall drift across a magnetic field

A transverse force can restore the zero-field drift of a collisional plasma.

## i. Overview

Consider steady motion in the plane perpendicular to a uniform magnetic field.
Let `b` be the signed gyrofrequency times the collision time. Write `f` and `g` for
the two components of the velocity that the applied forces would produce at zero field.
In the notation of Simon and Neidigh these are `D₀ F` and `D₀ G`. All velocities use
the same units. The model assumes linear isotropic drag and neglects inertia.

We solve the two coupled force balances for the actual velocity `(x, y)`. We then ask
which transverse drive gives a prescribed slope `y = s x`. The cases `s = 1` and
`s = -1` give equal component magnitudes. The condition stays meaningful even at
`b s = 1`, where the direct drive `f` must vanish but `g` may be nonzero.

We also model partial suppression by a transverse drag `g = -r y`, with `r ≥ 0`
measured relative to the original drag. This extra assumption extends the model
to interpolate between free Hall flow and complete blocking.

## ii. Key results

- `HallDrift.iff_components` solves the steady balance for both velocity components.
- `HallDrift.blocked_iff` characterizes complete suppression of the Hall flow.
- `HallDrift.exists_transverse_iff` tests whether a prescribed slope is attainable.
- `HallDrift.direct_lt_iff` compares the direct drift at two transverse drag strengths.

## iii. Table of contents

- A. Steady motion
- B. Control of the transverse flow
- C. Additional transverse drag

## iv. References

* A. Simon and R. V. Neidigh, Diffusion of Ions in a Plasma Across a Magnetic Field,
  ORNL-1890 (1955), Appendix A, equations (A.2)–(A.4). [ref: simon_neidigh_1955]
-/

@[expose] public section

namespace Plasma

/-!

## A. Steady motion

-/

/-- Steady drag and magnetic force balance for planar drift with Hall parameter `b`. -/
def HallDrift (b f g x y : ℝ) : Prop :=
  x - b * y = f ∧ y + b * x = g

namespace HallDrift

variable {b f g x y s : ℝ}

/-- A common rescaling of all velocity components preserves the balance. -/
lemma scale (h : HallDrift b f g x y) (c : ℝ) :
    HallDrift b (c * f) (c * g) (c * x) (c * y) := by
  rw [← h.1, ← h.2]
  constructor <;> ring

/-- The two components of the drift are uniquely determined for every real Hall parameter. -/
lemma iff_components :
    HallDrift b f g x y ↔
      x = (f + b * g) / (1 + b ^ 2) ∧ y = (g - b * f) / (1 + b ^ 2) := by
  have hd : 1 + b ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg b)).ne'
  rw [eq_div_iff hd, eq_div_iff hd]
  constructor
  · rintro ⟨rfl, rfl⟩
    constructor <;> ring
  · rintro ⟨hx, hy⟩
    constructor
    · apply mul_right_cancel₀ hd
      linear_combination hx - b * hy
    · apply mul_right_cancel₀ hd
      linear_combination hy + b * hx

/-- In drag units the applied power equals the squared speed for either field orientation. -/
lemma power (h : HallDrift b f g x y) : f * x + g * y = x ^ 2 + y ^ 2 := by
  rw [← h.1, ← h.2]
  ring

/-- With no transverse drive the field reduces the direct response by a factor of `1 + b²`. -/
lemma unopposed (h : HallDrift b f 0 x y) : x = f / (1 + b ^ 2) ∧ y = -b * x := by
  refine ⟨?_, ?_⟩
  · simpa only [mul_zero, add_zero] using (iff_components.mp h).1
  · linarith only [h.2]

/-!

## B. Control of the transverse flow

-/

/-- Blocking Hall flow restores the zero-field drift and fixes the compensating drive. -/
lemma blocked_iff (h : HallDrift b f g x y) : y = 0 ↔ x = f ∧ g = b * f := by
  constructor
  · intro hy
    have hx : x = f := by simpa only [hy, mul_zero, sub_zero] using h.1
    exact ⟨hx, by simpa only [hy, hx, zero_add] using h.2.symm⟩
  · rintro ⟨hx, hg⟩
    have he := h.2
    rw [hx, hg] at he
    exact add_right_cancel (he.trans (zero_add _).symm)

/-- A division-free relation between the velocity slope and the two applied drives. -/
lemma slope_iff (h : HallDrift b f g x y) :
    y = s * x ↔ (1 - b * s) * g = (b + s) * f := by
  rw [← h.1, ← h.2]
  constructor
  · intro hy
    rw [hy]
    ring
  · intro he
    apply mul_right_cancel₀ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg b)).ne'
    linear_combination he

/-- At fixed nonzero direct drive exactly the slopes with `b s ≠ 1` can be attained. -/
lemma exists_transverse_iff (hf : f ≠ 0) :
    (∃ g x y, HallDrift b f g x y ∧ y = s * x) ↔ b * s ≠ 1 := by
  constructor
  · rintro ⟨g, x, y, h, hy⟩ he
    apply hf
    rw [← h.1, hy, ← mul_assoc, he, one_mul, sub_self]
  · intro he
    have hd : 1 - b * s ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
    let x := f / (1 - b * s)
    refine ⟨s * x + b * x, x, s * x, ⟨?_, rfl⟩, rfl⟩
    calc
      x - b * (s * x) = x * (1 - b * s) := by ring
      _ = f := div_mul_cancel₀ f hd

/-!

## C. Additional transverse drag

-/

/-- An extra drag of relative strength `r` in the transverse direction changes the direct drift. -/
lemma direct_eq {r : ℝ} (hr : 0 ≤ r) (h : HallDrift b f (-r * y) x y) :
    x = f * (1 + r) / (1 + r + b ^ 2) := by
  rw [eq_div_iff (show 1 + r + b ^ 2 ≠ 0 from ne_of_gt (by nlinarith [sq_nonneg b]))]
  linear_combination (1 + r) * h.1 + b * h.2

/-- For a positive drive in a nonzero field, stronger transverse drag gives faster direct flow. -/
lemma direct_lt_iff {r₁ r₂ x₁ y₁ x₂ y₂ : ℝ} (hf : 0 < f) (hb : b ≠ 0)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (h₁ : HallDrift b f (-r₁ * y₁) x₁ y₁)
    (h₂ : HallDrift b f (-r₂ * y₂) x₂ y₂) : x₁ < x₂ ↔ r₁ < r₂ := by
  have hp := sq_pos_of_ne_zero hb
  rw [h₁.direct_eq hr₁, h₂.direct_eq hr₂, div_lt_div_iff₀ (by linarith) (by linarith),
    ← sub_pos, show f * (1 + r₂) * (1 + r₁ + b ^ 2) - f * (1 + r₁) * (1 + r₂ + b ^ 2) =
      f * b ^ 2 * (r₂ - r₁) by ring, mul_pos_iff_of_pos_left (mul_pos hf hp), sub_pos]

end HallDrift

end Plasma
