/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.AdiabaticInvariant
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Magnetic mirror exclusion on inverse-scale time intervals

A finite-time confinement criterion from the first adiabatic invariant.

## i. Overview

A spatial scale ε gives an action error bounded by ε squared times the
accumulated leakage. Restoring the original moment costs only the two endpoint
corrections. Thus for ε times the observation time bounded by a fixed slow
horizon, the total error is at most linear in ε for uniform profile bounds.

For positive reciprocal frequency the moment cannot exceed reciprocal frequency
times the conserved specific kinetic energy. A high-field region violating that
inequality even after subtracting the error is inaccessible on the given window.
This is an exclusion test and does not assert reflection or an arrival time.

## ii. Key results

- `Motion.action_error` bounds the corrected action.
- `Window.moment_error` proves inverse-scale stability of the physical moment.
- `Window.mirror_bound` limits the accessible field.
- `Window.confined` excludes an arbitrary outer region.

## iii. Table of contents

- A. Finite-time accuracy
- B. Magnetic barriers

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics.
  [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public noncomputable section

namespace Plasma.Gyro

open Matrix Set

/-!

## A. Finite-time accuracy

-/

variable {b : Vec → Vec} {k : Vec → ℝ} {ε T S C L : ℝ} {x v : ℝ → Vec}

/-- The derivative estimate is needed only until the observation time. -/
lemma Motion.action_error (h : Motion (b ∘ dilation ε) (k ∘ dilation ε) x v)
    (hr : ∀ s ∈ Icc 0 T, RegularAt b k (dilation ε (x s)) (v s))
    (hl : ∀ s ∈ Ico 0 T, |leakage b k (dilation ε (x s)) (v s)| ≤ L)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |action b k ε (dilation ε (x t)) (v t) - action b k ε (dilation ε (x 0)) (v 0)| ≤
      ε ^ 2 * L * t := by
  have hb (s : ℝ) (hs : s ∈ Ico 0 T) :
      ‖-(ε ^ 2 * leakage b k (dilation ε (x s)) (v s))‖ ≤ ε ^ 2 * L := by
    rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ε)]
    exact mul_le_mul_of_nonneg_left (hl s hs) (sq_nonneg _)
  have he := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs => (h.adiabatic_deriv s (hr s hs)).hasDerivWithinAt) hb t ht
  rwa [Real.norm_eq_abs, sub_zero] at he

/-- Local assumptions for an observation window of slow duration at most `S`. -/
structure Window (b : Vec → Vec) (k : Vec → ℝ) (ε : ℝ) (x v : ℝ → Vec)
    (T S C L : ℝ) : Prop where
  /-- The spatial scale is positive. -/
  scale : 0 < ε
  /-- The time horizon measured in slow time. -/
  horizon : ε * T ≤ S
  /-- The exact magnetic trajectory. -/
  orbit : Motion (b ∘ dilation ε) (k ∘ dilation ε) x v
  /-- Local field geometry and differentiability. -/
  regular : ∀ s ∈ Icc 0 T, RegularAt b k (dilation ε (x s)) (v s)
  /-- Bound for the explicit rotation primitive. -/
  size : ∀ s ∈ Icc 0 T, |correction b k (dilation ε (x s)) (v s)| ≤ C
  /-- Nonnegative leakage allowance. -/
  nonneg : 0 ≤ L
  /-- Spatial leakage bound for the unscaled profile. -/
  rate : ∀ s ∈ Ico 0 T, |leakage b k (dilation ε (x s)) (v s)| ≤ L

/-- Restore both endpoint corrections. The time may be as large as `S / ε`. -/
lemma Window.moment_error (h : Window b k ε x v T S C L) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |moment b k (dilation ε (x t)) (v t) - moment b k (dilation ε (x 0)) (v 0)| ≤
      ε * (2 * C + L * S) := by
  have ha := h.orbit.action_error h.regular h.rate ht
  have hs := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left ht.2 h.scale.le).trans
    h.horizon) (mul_nonneg h.scale.le h.nonneg)
  have he (s : ℝ) (hu : s ∈ Icc 0 T) :
      |ε * correction b k (dilation ε (x s)) (v s)| ≤ ε * C := by
    rw [abs_mul, abs_of_pos h.scale]
    exact mul_le_mul_of_nonneg_left (h.size s hu) h.scale.le
  unfold action at ha
  have hf := abs_le.mp (he 0 (left_mem_Icc.mpr (ht.1.trans ht.2)))
  have hg := abs_le.mp (he t ht)
  rw [abs_le] at ha ⊢
  constructor <;> linarith

/-!

## B. Magnetic barriers

-/

/-- A lower bound on the reciprocal frequency accessible at the particle position. -/
lemma Window.mirror_bound (h : Window b k ε x v T S C L) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hk : 0 < k (dilation ε (x t))) :
    2 * (moment b k (dilation ε (x 0)) (v 0) - ε * (2 * C + L * S)) ≤
      k (dilation ε (x t)) * (v 0 ⬝ᵥ v 0) := by
  have he := (abs_le.mp (h.moment_error ht)).1
  have hu := mul_nonneg hk.le (sq_nonneg (v t ⬝ᵥ b (dilation ε (x t))))
  unfold moment at he ⊢
  rw [h.orbit.energy_eq t] at he
  linarith

/-- If the field is sufficiently strong on and beyond a wall, the particle
cannot touch that wall during the certified time window. -/
lemma Window.confined (h : Window b k ε x v T S C L) (ρ : Vec → ℝ) (R : ℝ)
    (hk : ∀ s ∈ Icc 0 T, 0 < k (dilation ε (x s)))
    (hwall : ∀ z, R ≤ ρ z → k (dilation ε z) * (v 0 ⬝ᵥ v 0) <
      2 * (moment b k (dilation ε (x 0)) (v 0) - ε * (2 * C + L * S))) :
    ∀ t ∈ Icc 0 T, ρ (x t) < R := by
  intro t ht
  exact lt_of_not_ge fun hw => (hwall _ hw).not_ge (h.mirror_bound ht (hk t ht))

end Plasma.Gyro
