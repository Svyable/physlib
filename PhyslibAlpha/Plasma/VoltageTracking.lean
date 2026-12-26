/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.KineticDrift
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Voltage control of the electric field zero
A density floor converts voltage and charge errors into a position bound.

## i. Overview

Compare two regular solutions on a gap at the same time. Gauss controls
the oscillation of the field difference by the integrated absolute density
difference. The voltage fixes the mean difference. A density lower bound
between the two zeros is needed on only one solution.

## ii. Key results

* `tracking` gives the position estimate with a measured voltage mismatch.
* `fixedVoltage` specializes it to equal electrode voltage.
* `sharp` shows saturation of the voltage term on expanding sheets.

## iii. Table of contents

- A. Spatial comparison
- B. Electric field zeros
- C. Sharpness

## iv. References

The sharpness example uses the expanding solutions in KineticDrift.
-/

@[expose] public section
noncomputable section
namespace TwoStream.FieldZero.Voltage
open Set MeasureTheory Filter

/-! ## A. Spatial comparison -/

variable {d x y μ : ℝ} {f g : ℝ → ℝ}

/-- Control of the variation between two ordered spatial samples. -/
lemma variation (h : ∀ z, HasDerivAt f (g z) z) (c : Continuous g)
    (hx : x ∈ Icc 0 d) (hy : y ∈ Icc 0 d) (le : x ≤ y) :
    |f y-f x| ≤ ∫ z in (0:ℝ)..d, |g z| := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => h z)
    (c.intervalIntegrable x y)]
  exact (intervalIntegral.abs_integral_le_integral_abs le).trans
    (intervalIntegral.integral_mono_interval hx.1 le hy.2
      (Eventually.of_forall (fun z => abs_nonneg (g z))) (c.abs.intervalIntegrable 0 d))

/-- The average is attained. Compare to the average at either ordering. -/
lemma meanBound (h : ∀ z, HasDerivAt f (g z) z) (c : Continuous g)
    (hd : 0 < d) (hx : x ∈ Icc 0 d) :
    |f x| ≤ |(∫ z in (0:ℝ)..d, f z) / d| + ∫ z in (0:ℝ)..d, |g z| := by
  have cf := continuous_iff_continuousAt.mpr fun z => (h z).continuousAt
  let F := fun w => ∫ z in (0:ℝ)..w, f z
  have df (w : ℝ) : HasDerivAt F (f w) w :=
    intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable 0 w)
      cf.aestronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope F f hd
    (fun z _ => (df z).continuousAt.continuousWithinAt) (fun z _ => df z)
  rw [show F 0 = 0 by simp [F], sub_zero, sub_zero] at e
  have hm := Ioo_subset_Icc_self hu
  have v : |f x-f u| ≤ ∫ z in (0:ℝ)..d, |g z| := by
    rcases le_total u x with le | le
    · exact variation h c hm hx le
    · rw [abs_sub_comm]
      exact variation h c hx hm le
  calc
    |f x| = |f u+(f x-f u)| := by rw [add_sub_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (le_of_eq (congrArg abs e)) v)

lemma slope (h : ∀ z, HasDerivAt f (g z) z) (le : x ≤ y)
    (floor : ∀ z ∈ Icc x y, μ ≤ g z) : μ*(y-x) ≤ f y-f x := by
  rcases le.eq_or_lt with rfl | lt
  · simp
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope f g lt
    (fun z _ => (h z).continuousAt.continuousWithinAt) (fun z _ => h z)
  exact (le_div_iff₀ (sub_pos.mpr lt)).mp ((floor u (Ioo_subset_Icc_self hu)).trans_eq e)

/-! ## B. Electric field zeros -/

/-- Voltage in the signed field integral convention. -/
def voltage (m : Fields) (t d : ℝ) := ∫ z in (0:ℝ)..d, m.E t z

/-- Absolute density error integrated across the gap. -/
def mismatch (m n : Fields) (t d : ℝ) := ∫ z in (0:ℝ)..d, |m.ρ t z - n.ρ t z|

variable {m n : Fields} {q r : ℝ → ℝ} {t : ℝ}

/-- No matching initial states or damping assumption is required. -/
lemma tracking (a : Track m q) (b : Track n r) (hd : 0 < d)
    (hr : r t ∈ Icc 0 d)
    (floor : ∀ z ∈ uIcc (q t) (r t), μ ≤ m.ρ t z) :
    μ*|r t-q t| ≤ |(voltage m t d - voltage n t d)/d| + mismatch m n t d := by
  have e := meanBound (fun z => (a.gauss t z).fun_sub (b.gauss t z))
    ((a.gradients t).1.continuous.sub (b.gradients t).1.continuous) hd hr
  have cm : Continuous (m.E t) := continuous_iff_continuousAt.mpr fun z =>
    (a.gauss t z).continuousAt
  have cn : Continuous (n.E t) := continuous_iff_continuousAt.mpr fun z =>
    (b.gauss t z).continuousAt
  rw [b.zero t, sub_zero, intervalIntegral.integral_sub (cm.intervalIntegrable _ _)
    (cn.intervalIntegrable _ _)] at e
  apply le_trans _ e
  rcases le_total (q t) (r t) with h | h
  · rw [uIcc_of_le h] at floor
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have z := slope (a.gauss t) h floor
    rw [a.zero t, sub_zero] at z
    exact z.trans (le_abs_self _)
  · rw [uIcc_comm, uIcc_of_le h] at floor
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    have z := slope (a.gauss t) h floor
    rw [a.zero t, zero_sub] at z
    exact z.trans (neg_le_abs _)

/-- At fixed voltage the only input error is in the integrated density. -/
lemma fixedVoltage (a : Track m q) (b : Track n r) (hd : 0 < d)
    (hr : r t ∈ Icc 0 d)
    (floor : ∀ z ∈ uIcc (q t) (r t), μ ≤ m.ρ t z)
    (eq : voltage m t d = voltage n t d) : μ*|r t-q t| ≤ mismatch m n t d := by
  simpa only [eq, sub_self, zero_div, abs_zero, zero_add] using tracking a b hd hr floor

/-! ## C. Sharpness -/

open Ballistic

/-- The bound is attained for spatially uniform densities with different drift speeds. -/
lemma sharp (V σ t : ℝ) (hd : 0 < d) :
    density t * |center V t - center 0 t| =
      |(voltage (model 0 σ) t d - voltage (model V σ) t d)/d| +
        mismatch (model 0 σ) (model V σ) t d := by
  have c (v : ℝ) : Continuous ((model v σ).E t) :=
    continuous_iff_continuousAt.mpr fun z => (gauss v t z).continuousAt
  have e : (fun z => (model 0 σ).E t z - (model V σ).E t z) =
      fun _ => density t * (center V t - center 0 t) := by
    funext z
    change (z-center 0 t)/scale t - (z-center V t)/scale t = _
    unfold density
    ring
  have z : mismatch (model 0 σ) (model V σ) t d = 0 := by simp [mismatch,model]
  rw [z, add_zero, voltage, voltage, ← intervalIntegral.integral_sub
    ((c 0).intervalIntegrable _ _) ((c V).intervalIntegrable _ _), e,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_div_cancel_left₀ _ hd.ne',
    abs_mul, abs_of_pos (show 0 < density t from div_pos one_pos (pos t))]

end TwoStream.FieldZero.Voltage
