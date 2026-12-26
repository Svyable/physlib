/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Calculus.Taylor
public import PhyslibAlpha.Relativity.General.Metrics.Linearized.PlaneWaveMemory

/-!
# Finite-time strain bounds from peak tidal curvature

A bound on tidal curvature controls the change in strain on a finite interval.

## i. Overview

Taylor's theorem gives the exact strain remainder at an intermediate time.
If both endpoint rates vanish, applying the estimate from opposite ends to
the midpoint saves a factor of two. Only curvature inside the observation
window needs to be bounded.

## ii. Key results

- `strain_remainder` identifies one curvature sample giving the whole remainder.
- `strain_change_le` bounds the displacement between two stationary endpoints.

## iii. Table of contents

- A. Single-sample remainder
- B. Two stationary endpoints

## iv. References

* Direct calculation for the plane waves defined in `Linearized.PlaneWave`.
-/

@[expose] public section

namespace GeneralRelativity.Metrics.Linearized.PlaneWave

open scoped SpaceTime

open Set

variable (W : PlaneWave) (i j : Fin 3)

/-!
## A. Single-sample remainder
-/

/-- Some interior tidal reading equals the normalized strain remainder.
The order of the observation times is arbitrary. -/
lemma strain_remainder (h : ContDiff ℝ 2 W.profile) {a b : ℝ} (hab : a ≠ b) :
    ∃ c ∈ uIoo a b, W.strain i j b - W.strain i j a - (b - a) * deriv (W.strain i j) a =
      W.tide i j c * (b - a) ^ 2 := by
  have hs := W.strain_contDiff i j h
  obtain ⟨c, hc, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1)
    hab hs.contDiffOn
  have hd := (hs.differentiable (by norm_num) a).derivWithin
    (uniqueDiffOn_uIcc hab a left_mem_uIcc)
  rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one, hd,
    iteratedDeriv_succ, iteratedDeriv_one, strain_second W i j h] at he
  refine ⟨c, hc, ?_⟩
  norm_num [Nat.factorial, smul_eq_mul] at he
  linarith only [he]

/-!
## B. Two stationary endpoints
-/

/-- With both endpoint rates zero the memory is bounded by half the peak
tidal curvature times the squared duration. -/
lemma strain_change_le (h : ContDiff ℝ 2 W.profile) {a b M : ℝ} (hab : a ≤ b)
    (ha : deriv (W.strain i j) a = 0) (hb : deriv (W.strain i j) b = 0)
    (ht : ∀ t ∈ Ioo a b, |W.tide i j t| ≤ M) :
    |W.strain i j b - W.strain i j a| ≤ M * (b - a) ^ 2 / 2 := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  let m := (a + b) / 2
  have ham : a < m := by unfold m; linarith
  have hmb : m < b := by unfold m; linarith
  obtain ⟨u, hu, he⟩ := W.strain_remainder i j h ham.ne
  obtain ⟨v, hv, hf⟩ := W.strain_remainder i j h hmb.ne'
  rw [uIoo_of_lt ham] at hu
  rw [uIoo_comm, uIoo_of_lt hmb] at hv
  rw [ha, mul_zero, sub_zero] at he
  rw [hb, mul_zero, sub_zero] at hf
  have hlu := ht u ⟨hu.1, hu.2.trans hmb⟩
  have hlv := ht v ⟨ham.trans hv.1, hv.2⟩
  calc
    _ ≤ |W.strain i j m - W.strain i j b| + |W.strain i j m - W.strain i j a| := by
      rw [abs_sub_comm (W.strain i j m) (W.strain i j b)]
      exact abs_sub_le _ _ _
    _ ≤ M * (m - b) ^ 2 + M * (m - a) ^ 2 := by
      rw [hf, he, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (m - b)),
        abs_of_nonneg (sq_nonneg (m - a))]
      exact add_le_add (mul_le_mul_of_nonneg_right hlv (sq_nonneg _))
        (mul_le_mul_of_nonneg_right hlu (sq_nonneg _))
    _ = _ := by unfold m; ring

end GeneralRelativity.Metrics.Linearized.PlaneWave
