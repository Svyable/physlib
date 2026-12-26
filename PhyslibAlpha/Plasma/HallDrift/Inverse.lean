/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.HallDrift
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!

# Recovering the Hall parameter from velocity measurements

Two velocity components can distinguish a magnetic response from transverse drag.

## i. Overview

The known direct drive `f` gives the velocity in zero field. Suppose the only transverse
drive is a passive drag `g = -r y`, with unknown strength `r ≥ 0`. A direct velocity
measurement alone leaves every such strength possible whenever `0 < x ≤ f`.

Measuring a nonzero transverse velocity `y` as well determines both the signed Hall
parameter `b` and the drag strength. The possible observations lie in the disk with
diameter from `(0, 0)` to `(f, 0)`. Off the horizontal axis, every point of the disk
is attainable. On the axis only `(f, 0)` is attainable, and the drag is undetermined.
These are exact data tests for a steady linear model. They do not address measurement noise.

## ii. Key results

- `inverse_iff` determines both parameters when the transverse velocity is nonzero.
- `exists_passive_iff` characterizes all attainable velocity pairs.
- `exists_of_direct_iff` describes the loss of information from measuring only direct drift.

## iii. Table of contents

- A. Recovery from both components
- B. Measurement of direct drift alone

## iv. References

* A. Simon and R. V. Neidigh, Diffusion of Ions in a Plasma Across a Magnetic Field,
  ORNL-1890 (1955), Appendix A, equations (A.2)–(A.4), for the forward model.
  [ref: simon_neidigh_1955]
-/

@[expose] public section

namespace Plasma.HallDrift

variable {b f x y r : ℝ}

/-!

## A. Recovery from both components

-/

/-- A nonzero transverse velocity determines the Hall parameter and the relative drag. -/
lemma inverse_iff (hy : y ≠ 0) :
    HallDrift b f (-r * y) x y ↔
      b = (x - f) / y ∧ r = (f * x - x ^ 2 - y ^ 2) / y ^ 2 := by
  rw [eq_div_iff hy, eq_div_iff (pow_ne_zero 2 hy)]
  constructor
  · intro h
    exact ⟨by linarith only [h.1], by linarith only [h.power]⟩
  · rintro ⟨hb, hr⟩
    constructor
    · linarith only [hb]
    · apply mul_right_cancel₀ hy
      linear_combination x * hb + hr

/-- The disk test is sufficient off the axis, while on the axis the full drive is required. -/
lemma exists_passive_iff :
    (∃ b r : ℝ, 0 ≤ r ∧ HallDrift b f (-r * y) x y) ↔
      x ^ 2 + y ^ 2 ≤ f * x ∧ (y = 0 → x = f) := by
  constructor
  · rintro ⟨b, r, hr, h⟩
    refine ⟨?_, fun hy => (h.blocked_iff.mp hy).1⟩
    linarith only [h.power, mul_nonneg hr (sq_nonneg y)]
  · rintro ⟨hd, ha⟩
    by_cases hy : y = 0
    · rw [ha hy, hy]
      exact ⟨0, 0, le_rfl, by simp [HallDrift]⟩
    · refine ⟨(x - f) / y, (f * x - x ^ 2 - y ^ 2) / y ^ 2, ?_, (inverse_iff hy).mpr ⟨rfl, rfl⟩⟩
      exact div_nonneg (by linarith only [hd]) (sq_nonneg y)

/-!

## B. Measurement of direct drift alone

-/

/-- Every admissible direct velocity is compatible with every nonnegative transverse drag. -/
lemma exists_of_direct_iff (hf : 0 < f) (hr : 0 ≤ r) :
    (∃ b y, HallDrift b f (-r * y) x y) ↔ 0 < x ∧ x ≤ f := by
  have hp : 0 < 1 + r := by linarith
  constructor
  · rintro ⟨b, y, h⟩
    rw [h.direct_eq hr]
    have hd := add_pos_of_pos_of_nonneg hp (sq_nonneg b)
    refine ⟨div_pos (mul_pos hf hp) hd, (div_le_iff₀ hd).mpr ?_⟩
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg b)) hf.le
  · rintro ⟨hx, hxf⟩
    let b := Real.sqrt ((f - x) * (1 + r) / x)
    have hb : b ^ 2 * x = (f - x) * (1 + r) := by
      dsimp only [b]
      rw [Real.sq_sqrt (div_nonneg (mul_nonneg (sub_nonneg.mpr hxf) hp.le) hx.le),
        div_mul_cancel₀ _ hx.ne']
    let y := -b * x / (1 + r)
    have hy : y * (1 + r) = -b * x := div_mul_cancel₀ _ hp.ne'
    refine ⟨b, y, ?_, ?_⟩
    · apply mul_right_cancel₀ hp.ne'
      linear_combination hb - b * hy
    · linarith only [hy]

end Plasma.HallDrift
