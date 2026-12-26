/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringGrid

/-!
# Certified precision for the oblique triple

The grid gives a convergent finite formula for the noise threshold with explicit constant √54.

## i. Overview

Invert the oblique coordinate map. The sum of the absolute values of the
three coefficients is bounded by the weighted sum with weights 3, 3 and 6
in orthogonal coordinates. The direction (4,4,7) saturates this bound.
At resolution n the remaining uncertainty in the global optimum is at most
√54 divided by n, independently of how close a maximizing matrix is to singular.

## ii. Key results

- `Steering.test_width` and `Steering.width_sharp` determine the exact width constant.
- `Steering.noise_grid_interval` gives the finite enclosure for the threshold.

## iii. Table of contents

- A. Conditioning of the example
- B. Noise interval

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

/-! ## A. Conditioning of the example -/

lemma oblique_width {x y z u v w : ℝ} (hu : u = (8*x - 2*y - 2*z) / 12)
    (hv : v = (-2*x + 8*y - 2*z) / 12) (hw : w = (-x - y + 4*z) / 12) :
    |x| + |y| + |z| ≤ 3 * |u| + 3 * |v| + 6 * |w| := by
  have a := le_abs_self u
  have b := le_abs_self v
  have c := le_abs_self w
  have d := neg_le_abs u
  have e := neg_le_abs v
  have f := neg_le_abs w
  have hx : |x| ≤ (9 * |u| + 3 * |v| + 6 * |w|) / 5 := by
    rw [abs_le]; constructor <;> linarith
  have hy : |y| ≤ (3 * |u| + 9 * |v| + 6 * |w|) / 5 := by
    rw [abs_le]; constructor <;> linarith
  have hz : |z| ≤ (3 * |u| + 3 * |v| + 18 * |w|) / 5 := by
    rw [abs_le]; constructor <;> linarith
  linarith

lemma test_length (P : Triad) (x y z : ℝ) :
    radial (x • testA P + y • testB P + z • testC P) ^ 2 =
      ((8*x - 2*y - 2*z) / 12) ^ 2 + ((-2*x + 8*y - 2*z) / 12) ^ 2 +
      ((-x - y + 4*z) / 12) ^ 2 :=
  row_square P (Matrix.of fun _ => ![0, x, y, z]) 0

lemma test_width (P : Triad) : WidthBound (testA P) (testB P) (testC P) (Real.sqrt 54) := by
  intro x y z
  apply (oblique_width (x := x) (y := y) (z := z) rfl rfl rfl).trans
  refine (sq_le_sq₀ ?_ ?_).mp ?_
  · positivity
  · unfold radial
    positivity
  rw [mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 54), test_length]
  have aux (u v w : ℝ) : (3 * |u| + 3 * |v| + 6 * |w|) ^ 2 ≤ 54 * (u ^ 2 + v ^ 2 + w ^ 2) := by
    linarith only [sq_nonneg (|u| - |v|), sq_nonneg (2 * |u| - |w|),
      sq_nonneg (2 * |v| - |w|), sq_abs u, sq_abs v, sq_abs w]
  exact aux _ _ _

/-- The direction (4,4,7) rules out every smaller width constant. -/
lemma width_sharp (P : Triad) {K : ℝ} (hw : WidthBound (testA P) (testB P) (testC P) K) :
    Real.sqrt 54 ≤ K := by
  have h := hw 4 4 7
  let r := radial ((4 : ℝ) • testA P + (4 : ℝ) • testB P + (7 : ℝ) • testC P)
  have hr : r ^ 2 = 25 / 6 := by unfold r; rw [test_length]; norm_num
  have hn : 0 ≤ r := by unfold r radial; positivity
  have hh : 15 ≤ K * r := by
    change |(4 : ℝ)| + |(4 : ℝ)| + |(7 : ℝ)| ≤ K * r at h
    norm_num at h
    exact h
  rw [Real.sqrt_le_iff]
  constructor
  · by_contra! hk
    linarith [mul_nonpos_of_nonpos_of_nonneg hk.le hn]
  · have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 15) hh 2
    rw [mul_pow, hr] at hs
    linarith

/-! ## B. Noise interval -/

/-- A finite enclosure of the global optimum, at every positive resolution. -/
lemma noise_grid_interval (P : Triad) {n : ℕ} (hn : 0 < n) :
    let upper := 1 - gridBest n (testA P) (testB P) (testC P)
    collapseNoise (testA P) (testB P) (testC P) ∈ Set.Icc (upper - Real.sqrt 54 / n) upper := by
  obtain ⟨hl, hu⟩ := grid_bracket hn (Real.sqrt_nonneg _) (test_width P)
    (axis_trace _ _ _ _) (axis_trace _ _ _ _) (axis_trace _ _ _ _)
  dsimp only [collapseNoise]
  constructor <;> linarith

end Steering
