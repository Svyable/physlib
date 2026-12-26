/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Bondi.Stability

/-!
# Optimality of the uniform memory bound

Continuous angular sources can approach the quarter bound at the equator.

## i. Overview

Smooth out the two sign changes of the even source sign(|x| - 1/2)
by replacing sign(y) with y / (|y| + e). Reflection preserves the required
moments exactly. The loss in equatorial shear is at most e.

## ii. Key results

- `memory_bound_sharp` rules out any smaller universal factor.

## iii. Table of contents

- A. Compatible sources
- B. Equatorial response

## iv. References

* Direct consequence of the vacuum constraint in `Bondi.Memory`.
-/

@[expose] public section

namespace GeneralRelativity.Bondi

open Set

/-!
## A. Compatible sources
-/

/-- A continuous approximation of a sign change at the two half latitudes. -/
private noncomputable def profile (e x : ℝ) : ℝ :=
  (|x| - 1 / 2) / (abs (|x| - 1 / 2) + e)

variable {e : ℝ}

private lemma continuous_profile (he : 0 < e) : Continuous (profile e) := by
  have hc : Continuous (fun x : ℝ => |x| - 1 / 2) := continuous_id.abs.sub continuous_const
  exact hc.div (hc.abs.add continuous_const) (fun x => by positivity)

private lemma reflect (e : ℝ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    profile e (1 - x) = -profile e x := by
  unfold profile
  rw [abs_of_nonneg (sub_nonneg.mpr hx.2), abs_of_nonneg hx.1,
    show 1 - x - 1 / 2 = -(x - 1 / 2) by ring, abs_neg, neg_div]

private lemma half_zero (e : ℝ) : (∫ x in (0 : ℝ)..1, profile e x) = 0 := by
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) (profile e) 1
  have hr : (∫ x in (0 : ℝ)..1, profile e (1 - x)) =
      ∫ x in (0 : ℝ)..1, -profile e x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    exact fun _ hx => reflect e hx
  rw [hr, intervalIntegral.integral_neg, sub_self, sub_zero] at h
  linarith

private lemma compatible_profile (he : 0 < e) : CompatibleSource (profile e) := by
  have hc := continuous_profile he
  have hg : Continuous (fun x => x * profile e x) := continuous_id.mul hc
  have hr (x : ℝ) : profile e (-x) = profile e x := by simp [profile]
  constructor
  · have h := intervalIntegral.integral_comp_neg (a := 0) (b := 1) (profile e)
    simp only [hr, neg_zero, half_zero] at h
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
      (hc.intervalIntegrable 0 1), ← h, half_zero, add_zero]
  · have h := intervalIntegral.integral_comp_neg (a := 0) (b := 1)
      (fun x => x * profile e x)
    simp only [hr, neg_mul, intervalIntegral.integral_neg, neg_zero] at h
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (-1) 0)
      (hg.intervalIntegrable 0 1), ← h, neg_add_cancel]

/-!
## B. Equatorial response
-/

private lemma half_bound (he : 0 < e) :
    1 / 8 - e / 2 ≤ ∫ x in (0 : ℝ)..(1 / 2), (x - 1 / 2) * profile e x := by
  have hc : Continuous (fun x : ℝ => (1 / 2 - e) - x) :=
    continuous_const.sub continuous_id
  have hd (t : ℝ) : HasDerivAt (fun x => (1 / 2 - e) * x - x * x / 2)
      ((1 / 2 - e) - t) t := by
    have h := hasDerivAt_id' t
    convert (h.const_mul (1 / 2 - e)).sub ((h.mul h).div_const 2) using 1
    ring
  have hg : Continuous (fun x => (x - 1 / 2) * profile e x) :=
    (continuous_id.sub continuous_const).mul (continuous_profile he)
  calc
    _ = ∫ x in (0 : ℝ)..(1 / 2), (1 / 2 - e) - x := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        (hc.intervalIntegrable _ _)]
      ring
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on (by norm_num) (hc.intervalIntegrable _ _)
        (hg.intervalIntegrable _ _)
      intro x hx
      unfold profile
      rw [abs_of_nonneg hx.1, abs_of_nonpos (sub_nonpos.mpr hx.2), ← mul_div_assoc]
      apply (le_div_iff₀ (by linarith [hx.2] : 0 < -(x - 1 / 2) + e)).mpr
      nlinarith [sq_nonneg e]

private lemma moment_bound (he : 0 < e) :
    1 / 4 - e ≤ ∫ x in (0 : ℝ)..1, x * profile e x := by
  let G := fun x => (x - 1 / 2) * profile e x
  have hc := continuous_profile he
  have hg : Continuous G := (continuous_id.sub continuous_const).mul hc
  have hr : (∫ x in (0 : ℝ)..(1 / 2), G x) = ∫ x in (1 / 2 : ℝ)..1, G x := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1 / 2) G 1
    rw [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    intro x hx
    change (x - 1 / 2) * profile e x = (1 - x - 1 / 2) * profile e (1 - x)
    rw [reflect e ⟨hx.1, by linarith [hx.2]⟩]
    ring
  have ht : (∫ x in (0 : ℝ)..1, G x) = ∫ x in (0 : ℝ)..1, x * profile e x := by
    unfold G
    simp only [sub_mul]
    have hf : Continuous (fun x => x * profile e x) := continuous_id.mul hc
    have hk : Continuous (fun x => 1 / 2 * profile e x) := continuous_const.mul hc
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
      (hk.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      half_zero, mul_zero, sub_zero]
  rw [← ht, ← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 (1 / 2))
    (hg.intervalIntegrable _ 1), ← hr]
  exact (show (1 : ℝ) / 4 - e = (1 / 8 - e / 2) + (1 / 8 - e / 2) by ring).le.trans
    (add_le_add (half_bound he) (half_bound he))

/-- Every smaller constant fails already at the equator, with continuous compatible
sources bounded by one. The zero source and zero shear give the second reconstruction. -/
lemma memory_bound_sharp {c : ℝ} (hc : c < 1 / 4) :
    ∃ F C : ℝ → ℝ, Continuous F ∧ (∀ t ∈ Icc (-1) 1, |F t| ≤ 1) ∧
      RegularMemory F (fun t => (1 - t ^ 2) * C t) ∧ c < C 0 := by
  let e := (1 / 4 - c) / 2
  have he : 0 < e := by unfold e; linarith
  have hf := continuous_profile he
  obtain ⟨H, h⟩ := (regular_memory_iff hf).mpr (compatible_profile he)
  let C := fun x => H x / (1 - x ^ 2)
  have hw : (fun x => (1 - x ^ 2) * C x) = H := by
    funext x
    obtain ⟨V, hs, hn, _⟩ := h
    by_cases hz : 1 - x ^ 2 = 0
    · rcases mul_eq_zero.mp (show (x - 1) * (x + 1) = 0 by nlinarith) with hx | hx
      · rw [show x = 1 by linarith, hn]
        norm_num
      · rw [show x = -1 by linarith, hs.value]
        norm_num
    unfold C
    rw [mul_comm, div_mul_cancel₀ _ hz]
  refine ⟨profile e, C, hf, ?_, by rw [hw]; exact h, ?_⟩
  · intro t _
    unfold profile
    rw [abs_div, abs_of_pos (show 0 < abs (|t| - 1 / 2) + e by positivity)]
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right he.le)
  · have ha := angular_reconstruction h hf (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num)
    have hr := intervalIntegral.integral_comp_neg (a := 0) (b := 1)
      (fun x => (0 - x) * profile e x)
    have hp (t : ℝ) : profile e (-t) = profile e t := by simp [profile]
    simp only [hp, neg_zero, zero_sub, neg_neg] at ha hr
    rw [← hr] at ha
    have hb := moment_bound he
    norm_num [C]
    rw [ha]
    exact lt_of_lt_of_le (by unfold e; linarith) hb

end GeneralRelativity.Bondi
