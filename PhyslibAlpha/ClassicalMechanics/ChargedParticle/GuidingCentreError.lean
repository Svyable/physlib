/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!

# Guiding centre error in a straight magnetic field

A componentwise displacement estimate from the planar Lorentz equations.

## i. Overview

Use axes with the magnetic field in the third direction. Write `u` and `v` for
the first and second velocity components. The second component of the Lorentz
equation is `v' = f - ω u`, where `ω = q B / m` and `f = q E₂ / m`. All fields
are sampled on the actual particle trajectory. The signed reciprocal frequency
`κ` satisfies `κ ω = 1`. The comparison displacement `D` has rate `κ f = E₂ / B`.

The estimate separates the finite gyroradius at each endpoint from the accumulation
of error due to the variation of the reciprocal frequency. Rotating the two axes
gives the other component. This is a straight field estimate with no assumption
of periodic motion or averaging over phase.

## ii. Key results

- `ClassicalMechanics.GuidingCentre.hasDerivAt_error` isolates the residual drift.
- `ClassicalMechanics.GuidingCentre.displacement_le` bounds the actual orbit error.

## iii. Table of contents

- A. Lorentz cancellation
- B. Finite time error

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition,
  charged particle motion. [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.GuidingCentre

open Set

variable {x u v κ ω f D k : ℝ → ℝ}

/-!

## A. Lorentz cancellation

-/

/-- The coordinate of the instantaneous centre relative to the integrated electric drift. -/
def error (x v κ D : ℝ → ℝ) (t : ℝ) : ℝ := x t + κ t * v t - D t

/-- The transverse Lorentz equation cancels the fast velocity exactly. -/
lemma hasDerivAt_error {t u₀ ω₀ f₀ k₀ : ℝ} (hx : HasDerivAt x u₀ t)
    (hv : HasDerivAt v (f₀ - ω₀ * u₀) t) (hk : HasDerivAt κ k₀ t)
    (hd : HasDerivAt D (κ t * f₀) t) (hi : κ t * ω₀ = 1) :
    HasDerivAt (error x v κ D) (k₀ * v t) t := by
  refine ((hx.add (hk.mul hv)).sub hd).congr_deriv ?_
  linear_combination -u₀ * hi

/-!

## B. Finite time error

-/

/-- The raw displacement differs from the integrated electric drift by at most
two gyroradius bounds and a term proportional to the reciprocal frequency rate. -/
lemma displacement_le {a b R K V : ℝ} (hab : a ≤ b)
    (hx : ∀ t ∈ Icc a b, HasDerivAt x (u t) t)
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (f t - ω t * u t) t)
    (hk : ∀ t ∈ Icc a b, HasDerivAt κ (k t) t)
    (hd : ∀ t ∈ Icc a b, HasDerivAt D (κ t * f t) t)
    (hi : ∀ t ∈ Icc a b, κ t * ω t = 1)
    (hr : ∀ t ∈ Icc a b, |κ t * v t| ≤ R)
    (hK : ∀ t ∈ Ioo a b, |k t| ≤ K) (hV : ∀ t ∈ Ioo a b, |v t| ≤ V) :
    |x b - x a - (D b - D a)| ≤ 2 * R + K * V * (b - a) := by
  have ha := hr a (left_mem_Icc.mpr hab)
  have hb := hr b (right_mem_Icc.mpr hab)
  rcases hab.eq_or_lt with rfl | hlt
  · have := (abs_nonneg _).trans ha
    simpa using mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) this
  have he (t : ℝ) (ht : t ∈ Icc a b) :=
    hasDerivAt_error (hx t ht) (hv t ht) (hk t ht) (hd t ht) (hi t ht)
  obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope (error x v κ D) (fun t => k t * v t)
    hlt (fun t ht => (he t ht).continuousAt.continuousWithinAt)
    (fun t ht => he t (Ioo_subset_Icc_self ht))
  have he' : |error x v κ D b - error x v κ D a| ≤ K * V * (b - a) := by
    have hn := sub_pos.mpr hlt
    rw [← div_le_iff₀ hn, ← abs_of_pos hn, ← abs_div, ← hs, abs_mul]
    exact mul_le_mul (hK c hc) (hV c hc) (abs_nonneg _) ((abs_nonneg _).trans (hK c hc))
  rw [show x b - x a - (D b - D a) =
    κ a * v a - κ b * v b + (error x v κ D b - error x v κ D a) by unfold error; ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ he')
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add ha hb)

end ClassicalMechanics.GuidingCentre
