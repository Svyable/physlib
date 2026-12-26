/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.NonuniformCentre
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Accumulated error of the first-order magnetic drift

## i. Overview

The instantaneous centre velocity has a slow term proportional to the rotated
gradient of reciprocal frequency and a term quadratic in the rotating velocity.
Differentiating an explicit correction eliminates the latter. The remaining
error depends on the variation of the weighted gradient, which can be small
even over many cyclotron periods.

The comparison curve integrates the drift sampled at the particle, so no
independent evolution equation for the guiding centre is presumed.

## ii. Key results

- `Motion.hasDerivAt_corrected` removes the fast quadratic term exactly.
- `Motion.corrected_error` bounds the residual by a variation budget.
- `Motion.drift_error` restores both endpoint corrections for the physical centre.

## iii. Table of contents

- A. Removal of the rotating term
- B. Comparison over a finite time

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics.
  [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public noncomputable section

namespace Plasma.Cyclotron

open Set
open scoped ComplexConjugate

/-!

## A. Removal of the rotating term

-/

/-- Signed first-order drift for speed `V` and gradient `g` of reciprocal frequency. -/
def magneticDrift (V : ℝ) (g : ℂ) : ℂ := Complex.I * g * (V : ℂ) ^ 2 / 2

/-- Weight of the doubled rotation, using the gradient sampled along the trajectory. -/
def weight (κ : ℂ → ℝ) (x g : ℝ → ℂ) (t : ℝ) : ℂ := κ (x t) * conj (g t)

/-- Remove the quadratic oscillation from the instantaneous centre. -/
def corrected (κ : ℂ → ℝ) (x v g : ℝ → ℂ) (t : ℝ) : ℂ :=
  centre κ x v t - weight κ x g t * (v t * v t) / 4

private lemma split_drift (g v : ℂ) :
    rate (conj g * v).re * v =
      magneticDrift ‖v‖ g + Complex.I * conj g * v ^ 2 / 2 := by
  have he : (↑(conj g * v).re : ℂ) = (conj g * v + g * conj v) / 2 := by
    rw [eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)]
    apply Complex.ext <;> simp <;> ring
  unfold magneticDrift rate
  rw [he, ← Complex.mul_conj']
  ring

variable {Ω κ : ℂ → ℝ} {x v g W y : ℝ → ℂ}

/-- Differentiating the correction cancels the rotating term without time averaging. -/
lemma Motion.hasDerivAt_corrected (h : Motion Ω x v) (t : ℝ)
    (hi : κ (x t) * Ω (x t) = 1) (hd : DifferentiableAt ℝ κ (x t))
    (hg : ∀ w, fderiv ℝ κ (x t) w = (conj (g t) * w).re)
    {b : ℂ} (hw : HasDerivAt (weight κ x g) b t) :
    HasDerivAt (corrected κ x v g)
      (magneticDrift ‖v 0‖ (g t) - b * (v t * v t) / 4) t := by
  have he : (κ (x t) : ℂ) * rate (Ω (x t)) = Complex.I := by
    rw [rate, ← mul_assoc, ← Complex.ofReal_mul, hi, Complex.ofReal_one, one_mul]
  have hv := h.velocity t
  refine ((h.hasDerivAt_centre t hi hd).sub ((hw.mul (hv.mul hv)).div_const 4)).congr_deriv ?_
  rw [sampled, hg, split_drift, h.speed_eq t]
  change _ - (b * (v t * v t) + weight κ x g t *
    (rate (Ω (x t)) * v t * v t + v t * (rate (Ω (x t)) * v t))) / 4 = _
  have ha : weight κ x g t *
      (rate (Ω (x t)) * v t * v t + v t * (rate (Ω (x t)) * v t)) =
      2 * Complex.I * conj (g t) * v t ^ 2 := by
    unfold weight
    rw [← he]
    ring
  rw [ha]
  ring

/-!

## B. Comparison over a finite time

-/

variable (hi : ∀ s, κ (x s) * Ω (x s) = 1) (hd : ∀ s, DifferentiableAt ℝ κ (x s))
    (hg : ∀ s w, fderiv ℝ κ (x s) w = (conj (g s) * w).re)
    (hw : ∀ s, HasDerivAt (weight κ x g) (W s) s)
    (hy : ∀ s, HasDerivAt y (magneticDrift ‖v 0‖ (g s)) s)

include hi hd hg hw hy

/-- After correction the only cost is variation of the weighted gradient. -/
lemma Motion.corrected_error (h : Motion Ω x v) {A B : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ s, HasDerivAt A (B s) s) (hb : ∀ s ∈ Ico 0 t, ‖W s‖ ≤ B s) :
    ‖(corrected κ x v g t - y t) - (corrected κ x v g 0 - y 0)‖ ≤
      (A t - A 0) * (‖v 0‖ ^ 2 / 4) := by
  have he (s : ℝ) : HasDerivAt (fun u => corrected κ x v g u - y u)
      (-(W s * (v s * v s) / 4)) s := by
    refine ((h.hasDerivAt_corrected s (hi s) (hd s) (hg s) (hw s)).sub
      (hy s)).congr_deriv ?_
    ring
  rw [sub_mul]
  refine accumulated ht he (fun s => (ha s).mul_const (‖v 0‖ ^ 2 / 4)) ?_
  intro s hs
  rw [norm_neg, norm_div, norm_mul, norm_mul, h.speed_eq s, ← sq]
  have hn : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [hn, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (hb s hs) (div_nonneg (sq_nonneg _) (by norm_num))

/-- Error in the uncorrected centre displacement relative to the integrated drift. -/
lemma Motion.drift_error (h : Motion Ω x v) {A B : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ s, HasDerivAt A (B s) s) (hb : ∀ s ∈ Ico 0 t, ‖W s‖ ≤ B s) :
    ‖centre κ x v t - centre κ x v 0 - (y t - y 0)‖ ≤
      (A t - A 0 + ‖weight κ x g t‖ + ‖weight κ x g 0‖) * (‖v 0‖ ^ 2 / 4) := by
  let q (s : ℝ) := weight κ x g s * (v s * v s) / 4
  have hq (s : ℝ) : ‖q s‖ = ‖weight κ x g s‖ * (‖v 0‖ ^ 2 / 4) := by
    have hn : ‖(4 : ℂ)‖ = 4 := by norm_num
    unfold q
    rw [norm_div, norm_mul, norm_mul, h.speed_eq s, hn, ← sq,
      mul_div_assoc]
  let d (s : ℝ) := corrected κ x v g s - y s
  have he : centre κ x v t - centre κ x v 0 - (y t - y 0) =
      d t - d 0 + q t - q 0 := by
    unfold d corrected q
    ring
  rw [he, add_mul, add_mul, ← hq t, ← hq 0]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (h.corrected_error hi hd hg hw hy ht ha hb) le_rfl)) le_rfl)

end Plasma.Cyclotron
