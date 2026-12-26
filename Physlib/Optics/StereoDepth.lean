/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Depth uncertainty in rectified stereo imaging

A bounded disparity error gives an exact set of compatible depths for two pinhole cameras.

## i. Overview

The cameras have parallel optical axes, equal focal length and a horizontal baseline.
Image coordinates are relative to the principal points. We model a single matched point
with positive depth, ignoring lens distortion. The product of focal length and baseline
is denoted by `k`. Disparity and focal length use the same image units.

## ii. Key results

- `Optics.Stereo.compatible_iff` gives both endpoints when the error is below the reading.
- `Optics.Stereo.unbounded_iff` characterizes loss of any finite upper depth bound.
- `Optics.Stereo.guarantee_iff` tests a proposed estimate against the two extreme depths.
- `Optics.Stereo.minimax_iff` identifies the unique optimal absolute error estimate.

## iii. Table of contents

- A. Projection and disparity
- B. Depth bounds

## iv. References

- Basic 3D Geometry for One and Two Cameras, equation (7).
  https://www.ski.org/sites/default/files/publications/3dgeometry.pdf

-/

@[expose] public section

namespace Optics.Stereo

noncomputable section

/-!

## A. Projection and disparity

-/

/-- Horizontal image coordinate for a point at transverse offset `x` and depth `z`. -/
def project (f x z : ℝ) : ℝ := f * x / z

/-- The unknown transverse coordinate cancels from the left minus right disparity. -/
lemma disparity_eq (f b x z : ℝ) :
    project f x z - project f (x - b) z = f * b / z := by
  unfold project
  ring

/-- A positive depth is compatible with measured disparity `d` up to absolute error `ε`. -/
def Compatible (k d ε z : ℝ) : Prop := 0 < z ∧ |k / z - d| ≤ ε

/-!

## B. Depth bounds

-/

variable {k d ε z : ℝ}

private lemma compatible_iff_mul :
    Compatible k d ε z ↔ 0 < z ∧ (d - ε) * z ≤ k ∧ k ≤ (d + ε) * z := by
  unfold Compatible
  refine and_congr_right fun hz => ?_
  rw [abs_le, ← le_div_iff₀ hz, ← div_le_iff₀ hz]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

/-- Both endpoints are included, even for a measurement with zero error. -/
lemma compatible_iff (hk : 0 < k) (hε : 0 ≤ ε) (hd : ε < d) :
    Compatible k d ε z ↔ k / (d + ε) ≤ z ∧ z ≤ k / (d - ε) := by
  have hp : 0 < d + ε := by linarith
  rw [compatible_iff_mul, div_le_iff₀ hp, le_div_iff₀ (sub_pos.mpr hd),
    mul_comm z (d + ε), mul_comm z (d - ε)]
  exact ⟨fun h => h.2.symm, fun h =>
    ⟨lt_of_lt_of_le (div_pos hk hp) ((div_le_iff₀ hp).mpr (by rw [mul_comm]; exact h.1)),
      h.symm⟩⟩

/-- When zero lies in the disparity interval, every depth beyond the near endpoint fits. -/
lemma compatible_iff_of_le (hk : 0 < k) (hp : 0 < d + ε) (hd : d ≤ ε) :
    Compatible k d ε z ↔ k / (d + ε) ≤ z := by
  rw [compatible_iff_mul]
  constructor
  · exact fun h => (div_le_iff₀ hp).mpr (by rw [mul_comm]; exact h.2.2)
  · intro h
    have hz := lt_of_lt_of_le (div_pos hk hp) h
    exact ⟨hz, (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hd) hz.le).trans hk.le,
      by rw [mul_comm]; exact (div_le_iff₀ hp).mp h⟩

/-- Arbitrarily large depths fit precisely when the interval reaches zero from above. -/
lemma unbounded_iff (hk : 0 < k) (hp : 0 < d + ε) :
    (∀ M : ℝ, ∃ z, M < z ∧ Compatible k d ε z) ↔ d ≤ ε := by
  constructor
  · intro h
    by_contra! hd
    obtain ⟨z, hz, hc⟩ := h (k / (d - ε))
    exact (not_le.mpr hz) ((le_div_iff₀ (sub_pos.mpr hd)).mpr
      (by rw [mul_comm]; exact (compatible_iff_mul.mp hc).2.1))
  · intro hd M
    exact ⟨max (M + 1) (k / (d + ε)), lt_of_lt_of_le (by linarith) (le_max_left _ _),
      (compatible_iff_of_le hk hp hd).mpr (le_max_right _ _)⟩

/-- A uniform absolute error guarantee is equivalent to covering both extreme depths. -/
lemma guarantee_iff (hk : 0 < k) (hε : 0 ≤ ε) (hd : ε < d) (a r : ℝ) :
    (∀ z, Compatible k d ε z → |z - a| ≤ r) ↔
      a - r ≤ k / (d + ε) ∧ k / (d - ε) ≤ a + r := by
  have h : k / (d + ε) ≤ k / (d - ε) :=
    div_le_div_of_nonneg_left hk.le (sub_pos.mpr hd) (by linarith)
  simp only [compatible_iff hk hε hd, abs_le]
  constructor
  · intro H
    have hl := (H _ ⟨le_rfl, h⟩).1
    have hu := (H _ ⟨h, le_rfl⟩).2
    constructor <;> linarith
  · rintro ⟨hl, hu⟩ z ⟨hz, hz'⟩
    constructor <;> linarith

/-- No estimate can guarantee an error smaller than half the feasible width. -/
lemma half_width_le (hk : 0 < k) (hε : 0 ≤ ε) (hd : ε < d) {a r : ℝ}
    (h : ∀ z, Compatible k d ε z → |z - a| ≤ r) :
    (k / (d - ε) - k / (d + ε)) / 2 ≤ r := by
  obtain ⟨hl, hu⟩ := (guarantee_iff hk hε hd a r).mp h
  linarith

/-- Half the feasible width is achievable only by reporting the midpoint. -/
lemma minimax_iff (hk : 0 < k) (hε : 0 ≤ ε) (hd : ε < d) (a : ℝ) :
    (∀ z, Compatible k d ε z → |z - a| ≤ (k / (d - ε) - k / (d + ε)) / 2) ↔
      a = (k / (d + ε) + k / (d - ε)) / 2 := by
  rw [guarantee_iff hk hε hd]
  constructor
  · rintro ⟨hl, hu⟩
    linarith
  · intro ha
    constructor <;> linarith

end

end Optics.Stereo
