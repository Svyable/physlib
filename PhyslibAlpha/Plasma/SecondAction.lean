/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.AdiabaticConfinement
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Second-order adiabatic stability

A frozen velocity equation suffices for stability through inverse-square times.

## i. Overview

The first correction leaves a spatial leakage of order ε squared. A second
primitive integrates that leakage along the frozen circular motion. Its
spatial derivative then enters with a third power of ε. The frozen equation
is a field hypothesis. In particular it cannot be solved by a single-valued
primitive when the leakage has nonzero mean around a velocity circle.

## ii. Key results

- `Motion.second_deriv` computes the exact remaining rate.
- `inverse_square` bounds the uncorrected observable including both endpoints.
- `Motion.second_stability` applies the estimate to the signed magnetic moment.

## iii. Table of contents

- A. Second correction
- B. Long time estimate

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics.
  [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public noncomputable section

namespace Plasma.Gyro

open Matrix Set

/-!

## A. Second correction

-/

/-- The velocity equation and regularity required of a second primitive. -/
structure SecondAt (b : Vec → Vec) (k : Vec → ℝ) (P : Vec × Vec → ℝ) (z w : Vec) : Prop where
  /-- Field hypotheses for the first correction. -/
  field : RegularAt b k z w
  /-- Joint phase-space derivative. -/
  smooth : DifferentiableAt ℝ P (z, w)
  /-- Only the velocity derivative enters this equation. -/
  rotation : fderiv ℝ P (z, w) (0, (k z)⁻¹ • (w ⨯₃ b z)) = leakage b k z w

/-- Signed action corrected through degree two in the spatial scale. -/
def secondAction (b : Vec → Vec) (k : Vec → ℝ) (P : Vec × Vec → ℝ) (ε : ℝ) (z w : Vec) :=
  action b k ε z w + ε ^ 2 * P (z, w)

variable {b : Vec → Vec} {k : Vec → ℝ} {P : Vec × Vec → ℝ}
    {ε T S C D L : ℝ} {x v : ℝ → Vec}

/-- Cancellation of the entire second-order term along the original Lorentz orbit. -/
lemma Motion.second_deriv (h : Motion (b ∘ dilation ε) (k ∘ dilation ε) x v) (s : ℝ)
    (hp : SecondAt b k P (dilation ε (x s)) (v s)) :
    HasDerivAt (fun t => secondAction b k P ε (dilation ε (x t)) (v t))
      (ε ^ 3 * fderiv ℝ P (dilation ε (x s), v s) (v s, 0)) s := by
  have hz : HasDerivAt (fun t => dilation ε (x t)) (ε • v s) s :=
    (dilation ε).hasFDerivAt.comp_hasDerivAt s (h.position s)
  let a := (k (dilation ε (x s)))⁻¹ • (v s ⨯₃ b (dilation ε (x s)))
  have hv : HasDerivAt v a s := h.velocity s
  have hd := hp.smooth.hasFDerivAt.comp_hasDerivAt_of_eq s (hz.prodMk hv) rfl
  refine ((h.adiabatic_deriv s hp.field).add (hd.const_mul (ε ^ 2))).congr_deriv ?_
  have he : (ε • v s, a) = ε • (v s, (0 : Vec)) + (0, a) := by ext <;> simp
  rw [he, map_add, map_smul, smul_eq_mul, show fderiv ℝ P (dilation ε (x s), v s) (0, a) =
    leakage b k (dilation ε (x s)) (v s) from hp.rotation]
  ring

/-!

## B. Long time estimate

-/

/-- A cubic derivative budget and two bounded correctors give a linear error on
the horizon `ε ^ 2 * T ≤ S`. The displayed bound keeps the second endpoint cost. -/
lemma inverse_square {m q p r : ℝ → ℝ} (hε : 0 < ε) (hl : 0 ≤ L) (hs : ε ^ 2 * T ≤ S)
    (hd : ∀ s ∈ Icc 0 T, HasDerivAt (fun u => m u - ε * q u + ε ^ 2 * p u) (ε ^ 3 * r s) s)
    (hr : ∀ s ∈ Ico 0 T, |r s| ≤ L)
    (hq : ∀ s ∈ Icc 0 T, |q s| ≤ C) (hp : ∀ s ∈ Icc 0 T, |p s| ≤ D)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |m t - m 0| ≤ ε * (2 * C + L * S) + 2 * ε ^ 2 * D := by
  have hb (s : ℝ) (hu : s ∈ Ico 0 T) : ‖ε ^ 3 * r s‖ ≤ ε ^ 3 * L := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hε 3)]
    exact mul_le_mul_of_nonneg_left (hr s hu) (pow_pos hε 3).le
  have ha := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hu => (hd s hu).hasDerivWithinAt) hb t ht
  rw [Real.norm_eq_abs, sub_zero, abs_le] at ha
  have he := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left ht.2 (sq_nonneg ε)).trans hs) (mul_nonneg hε.le hl)
  have hc (s : ℝ) (hu : s ∈ Icc 0 T) : |ε * q s| ≤ ε * C := by
    rw [abs_mul, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left (hq s hu) hε.le
  have hf (s : ℝ) (hu : s ∈ Icc 0 T) : |ε ^ 2 * p s| ≤ ε ^ 2 * D := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
    exact mul_le_mul_of_nonneg_left (hp s hu) (sq_nonneg _)
  have hz := left_mem_Icc.mpr (ht.1.trans ht.2)
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (hc t ht), abs_le.mp (hc 0 hz),
    abs_le.mp (hf t ht), abs_le.mp (hf 0 hz)]

/-- Signed magnetic moment stability on the longer observation window. -/
lemma Motion.second_stability (h : Motion (b ∘ dilation ε) (k ∘ dilation ε) x v)
    (hε : 0 < ε) (hl : 0 ≤ L) (hs : ε ^ 2 * T ≤ S)
    (hd : ∀ s ∈ Icc 0 T, SecondAt b k P (dilation ε (x s)) (v s))
    (hr : ∀ s ∈ Ico 0 T, |fderiv ℝ P (dilation ε (x s), v s) (v s, 0)| ≤ L)
    (hq : ∀ s ∈ Icc 0 T, |correction b k (dilation ε (x s)) (v s)| ≤ C)
    (hp : ∀ s ∈ Icc 0 T, |P (dilation ε (x s), v s)| ≤ D)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |moment b k (dilation ε (x t)) (v t) - moment b k (dilation ε (x 0)) (v 0)| ≤
      ε * (2 * C + L * S) + 2 * ε ^ 2 * D :=
  inverse_square (m := fun s => moment b k (dilation ε (x s)) (v s))
    (q := fun s => correction b k (dilation ε (x s)) (v s))
    (p := fun s => P (dilation ε (x s), v s))
    (r := fun s => fderiv ℝ P (dilation ε (x s), v s) (v s, 0))
    hε hl hs (fun s hu => h.second_deriv s (hd s hu)) hr hq hp ht

end Plasma.Gyro
