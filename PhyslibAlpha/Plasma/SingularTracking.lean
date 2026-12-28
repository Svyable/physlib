/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.VoltageTracking
public import PhyslibAlpha.Plasma.VirtualCathode
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Cubic tracking at a singular virtual cathode
A slow stream stopping at the join pins the field zero by a cubic estimate.

## i. Overview

Integrated Gauss and common voltage bound the field error even for integrable
singular densities. The cold branch equations then control the inverse field
without differentiating the field at the join. Coordinates point outwards.

## ii. Key results

* `fieldBound` compares continuous fields with integrable charge error.
* `cubic` controls position directly from the branch equations.
* `joined` locates a perturbed zero on either side of the join.

## iii. Table of contents

- A. Integrated charge
- B. Cold streams
- C. Joined profiles

## iv. References

The branch and matching equations are those of TwoStream and VirtualCathode.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Singular
open Set MeasureTheory Filter VirtualCathode

/-! ## A. Integrated charge -/

variable {d : ℝ} {f g : ℝ → ℝ}

/-- The mean field difference vanishes at some sample in the gap. -/
lemma sample (hd : 0 < d) (cf : Continuous f)
    (eq : (∫ z in (0:ℝ)..d, f z) = 0) : ∃ z ∈ Icc 0 d, f z = 0 := by
  let F := fun w => ∫ z in (0:ℝ)..w, f z
  have df (w : ℝ) : HasDerivAt F (f w) w :=
    intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable 0 w)
      cf.aestronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope F f hd
    (fun z _ => (df z).continuousAt.continuousWithinAt) (fun z _ => df z)
  exact ⟨u,Ioo_subset_Icc_self hu,by simpa [F,eq] using e⟩

/-- Only integrated Gauss is needed. The charge error may be unbounded. -/
lemma fieldBound (hd : 0 < d) (cf : Continuous f)
    (eq : (∫ z in (0:ℝ)..d, f z) = 0) (ig : IntervalIntegrable g volume 0 d)
    (law : ∀ x ∈ Icc 0 d, ∀ y ∈ Icc 0 d, x ≤ y → f y - f x = ∫ z in x..y, g z)
    {w : ℝ} (hw : w ∈ Icc 0 d) : |f w| ≤ ∫ z in (0:ℝ)..d, |g z| := by
  obtain ⟨u,hu,e⟩ := sample hd cf eq
  have aux (x) (hx : x ∈ Icc 0 d) (y) (hy : y ∈ Icc 0 d) (l : x ≤ y) :
      |f y - f x| ≤ ∫ z in (0:ℝ)..d, |g z| := by
    rw [law x hx y hy l]
    exact (intervalIntegral.abs_integral_le_integral_abs l).trans
      (intervalIntegral.integral_mono_interval hx.1 l hy.2
        (Eventually.of_forall (fun z => abs_nonneg (g z))) ig.abs)
  rcases le_total u w with l | l
  · simpa [e] using aux u hu w hw l
  · simpa [e] using aux w hw u hu l

/-! ## B. Cold streams -/

variable {p : Profile} {k T : ℝ} {x a y b : ℝ → ℝ}

lemma rate (h : Branch p k T x a) (m : p.m = 0) {u : ℝ} (hu : u ∈ Ioo 0 T) :
    6*k^4*deriv x u ≤ 3*a u^2*deriv a u := by
  have dx : 0 < deriv x u := by
    apply pos_of_mul_pos_right _ (h.sign u hu).le
    rw [h.work u hu]
    exact mul_pos (mul_pos two_pos hu.1) (p.slow_pos hu.1)
  have lo : 2*k^2*p.slow u ≤ a u^2 := by
    rw [h.invariant (Ioo_subset_Icc_self hu), mul_pow, p.critical_sq, p.increment,
      Profile.slow, m, zero_add]
    have r := p.hr
    have s := p.ratio_nonneg u
    linear_combination sq_nonneg (a 0) +
      2 * k^2 * (mul_nonneg r (mul_nonneg (sq_nonneg u) s))
  have hs := p.slow_pos hu.1
  have hf := p.fast_pos u
  have r := p.hr
  rw [h.density hu]
  calc
    _ = 3*(2*k^2*p.slow u)*(k^2 / p.slow u * deriv x u) := by field_simp; ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left lo (by norm_num))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) dx.le)
      (by positivity) (by positivity)

/-- The singular endpoint needs continuity alone. -/
lemma cubic (h : Branch p k T x a) (m : p.m = 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    6*k^4*x t ≤ a t^3 - a 0^3 := by
  rcases ht.1.eq_or_lt with e | e
  · simp [← e,h.origin]
  let F := fun u => a u^3 - 6*k^4*x u
  have c : ContinuousOn F (Icc 0 t) :=
    ((h.ca.pow 3).sub (h.cx.const_mul _)).mono (Icc_subset_Icc_right ht.2)
  obtain ⟨u,hu,z⟩ := exists_hasDerivAt_eq_slope F
    (fun u => 3*a u^2*deriv a u - 6*k^4*deriv x u) e c (by
      intro u hu
      have v : u ∈ Ioo 0 T := ⟨hu.1,hu.2.trans_le ht.2⟩
      simpa using! (((h.da u v).hasDerivAt.pow 3).fun_sub
        ((h.dx u v).hasDerivAt.const_mul (6*k^4))))
  have w := (le_div_iff₀ (sub_pos.mpr e)).mp
    ((sub_nonneg.mpr (rate h m ⟨hu.1,hu.2.trans_le ht.2⟩)).trans_eq z)
  simp only [F,h.origin,mul_zero,sub_zero] at w
  linarith

/-! ## C. Joined profiles -/

/-- At equal voltage the cube of the total absolute charge error controls
the shift of any competing zero. The smaller transmitted current suffices. -/
lemma joined {s : Shape} (h : Joined s k d x a y b) (hd : 0 < d)
    {E H : ℝ → ℝ} (left : ∀ u ∈ Icc 0 s.l, E (x s.l - x u) = -a u)
    (right : ∀ u ∈ Icc 0 s.u, E (x s.l + y u) = b u)
    (cf : Continuous (fun z => E z - H z))
    (eq : (∫ z in (0:ℝ)..d, E z - H z) = 0) (ig : IntervalIntegrable g volume 0 d)
    (law : ∀ u ∈ Icc 0 d, ∀ v ∈ Icc 0 d, u ≤ v →
      (E v - H v) - (E u - H u) = ∫ z in u..v, g z)
    {w : ℝ} (hw : w ∈ Icc 0 d) (zero : H w = 0) :
    6*k^4*|w - x s.l| ≤ (∫ z in (0:ℝ)..d, |g z|)^3 := by
  have e := fieldBound hd cf eq ig law hw
  rw [zero,sub_zero] at e
  refine le_trans ?_ (pow_le_pow_left₀ (abs_nonneg _) e 3)
  rcases le_total w (x s.l) with l | l
  · obtain ⟨u,hu,v⟩ := intermediate_value_Icc s.hl.le h.left.cx
      (show x s.l - w ∈ Icc (x 0) (x s.l) from
        ⟨by rw [h.left.origin]; exact sub_nonneg.mpr l, sub_le_self _ hw.1⟩)
    have z := cubic h.left rfl hu
    rw [h.traces.1,zero_pow (by decide : 3 ≠ 0),sub_zero] at z
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr l),← v,
      show w = x s.l - x u by linarith, left u hu,abs_neg,← abs_pow]
    have kq := le_mul_of_one_le_left h.right.amplitude.le s.hq
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ h.right.amplitude.le kq 4) (by norm_num : (0:ℝ) ≤ 6))
      (show 0 ≤ x u by linarith)).trans (z.trans (le_abs_self _))
  · obtain ⟨u,hu,v⟩ := intermediate_value_Icc s.hu.le h.right.cx
      (show w - x s.l ∈ Icc (y 0) (y s.u) from
        ⟨by rw [h.right.origin]; exact sub_nonneg.mpr l, by linarith [h.gap,hw.2]⟩)
    have z := cubic h.right rfl hu
    rw [h.traces.2,zero_pow (by decide : 3 ≠ 0),sub_zero] at z
    rw [abs_of_nonneg (sub_nonneg.mpr l),← v,
      show w = x s.l + y u by linarith, right u hu,← abs_pow]
    exact z.trans (le_abs_self _)

end TwoStream.Singular
