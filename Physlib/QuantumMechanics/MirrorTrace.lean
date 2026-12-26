/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.QuantumMechanics.MirrorConformal
public import Physlib.QuantumMechanics.MirrorSplit
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrated chord distortion for a smooth mirror

Pass the symmetric point-splitting limit through the spatial integral.

## i. Overview

A uniform cubic bound controls the normalized chord error on the entire period.
The logarithm is then taken in a fixed neighborhood of one. The integrated limit
and the independently convergent spectral series give a criterion in terms of
a trace at strictly positive separations.

## ii. Key results

- `integrated_limit` removes the separation parameter under the integral.
- `trace_criterion` isolates the comparison of two regularized quantities.

## iii. Table of contents

- A. Domination
- B. Integrated trace
- C. Specialization to the pulse

## iv. References

- None.
-/

@[expose] public section

namespace QuantumMechanics.DynamicalCasimir.MirrorTrace
open Real Filter Topology Mirror MirrorSplit MirrorAnomaly MirrorUltraviolet Constants
noncomputable section

/-!
## A. Domination
-/

lemma cubic_bound {f g k l : ℝ → ℝ} {C h : ℝ} (hc : 0 ≤ C)
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, HasDerivAt g (k x) x)
    (hk : ∀ x, HasDerivAt k (l x) x) (h₀ : f 0 = 0) (h₁ : g 0 = 0) (h₂ : k 0 = 0)
    (hb : ∀ x ∈ Set.Icc 0 h, ‖l x‖ ≤ C) (hh : 0 ≤ h) : ‖f h‖ ≤ C * h ^ 3 := by
  have step {u v : ℝ → ℝ} {B : ℝ} (hu : ∀ x, HasDerivAt u (v x) x)
      (hz : u 0 = 0) (hB : 0 ≤ B) (hv : ∀ x ∈ Set.Icc 0 h, ‖v x‖ ≤ B) :
      ∀ x ∈ Set.Icc 0 h, ‖u x‖ ≤ B * h := by
    intro x hx
    have ht := (convex_Icc (𝕜 := ℝ) (0 : ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ ↦ (hu y).hasDerivWithinAt) hv (Set.left_mem_Icc.mpr hh) hx
    rw [hz, sub_zero, sub_zero, Real.norm_of_nonneg hx.1] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left hx.2 hB)
  have h₃ := step hk h₂ hc hb
  have h₄ := step hg h₁ (by positivity : 0 ≤ C * h) h₃
  have h₅ := step hf h₀ (by positivity : 0 ≤ C * h * h) h₄ h (Set.right_mem_Icc.mpr hh)
  exact h₅.trans_eq (by ring)

variable (P : Lift)

/-- Third separation derivative of the difference between the chord and
the reference chord scaled by local slope. -/
def jerk (x h : ℝ) :=
  -cos (angle P x h) * speedAt P x h ^ 3 -
    3 * sin (angle P x h) * speedAt P x h * accel P x h +
    cos (angle P x h) * (π / 2 * (P.r (x + h) + P.r (x - h))) +
    P.p x * cos (π * h) * π ^ 3

lemma chord_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Icc (0 : ℝ) 2, ∀ h ∈ Set.Icc (0 : ℝ) 1,
    ‖sin (angle P x h) - P.p x * sin (π * h)‖ ≤ C * h ^ 3 := by
  have cf := continuous_iff_continuousAt.mpr fun x ↦ (P.dF x).continuousAt
  have cp := continuous_iff_continuousAt.mpr fun x ↦ (P.dp x).continuousAt
  have cq := continuous_iff_continuousAt.mpr fun x ↦ (P.dq x).continuousAt
  have cr := P.cr
  have hj : Continuous (fun z : ℝ × ℝ => jerk P z.1 z.2) := by
    unfold jerk angle speedAt accel
    fun_prop
  obtain ⟨C, hb⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hj.continuousOn (s := Set.Icc 0 2 ×ˢ Set.Icc 0 1))
  refine ⟨|C|, abs_nonneg _, ?_⟩
  intro x hx h hh
  have d (u : ℝ) := (hasDerivAt_id' u).const_mul π
  have a (u : ℝ) := angle_deriv P x u
  have b (u : ℝ) := speed_deriv P x u
  have c (u : ℝ) : HasDerivAt (accel P x) (π / 2 * (P.r (x + u) + P.r (x - u))) u := by
    have e := hasDerivAt_id' u
    have s := (P.dq (x + u)).comp u (e.const_add x)
    have t := (P.dq (x - u)).comp u (e.const_sub x)
    simpa [accel, Function.comp_def] using! ((s.fun_sub t).const_mul (π / 2))
  have hf (u : ℝ) := (a u).sin.fun_sub ((d u).sin.const_mul (P.p x))
  have hg (u : ℝ) := ((a u).cos.fun_mul (b u)).fun_sub
    (((d u).cos.mul_const (π * 1)).const_mul (P.p x))
  refine cubic_bound (abs_nonneg C) hf hg (l := jerk P x) ?_ (by simp [angle])
    (by simp [angle, speedAt]; ring) (by simp [angle, accel]) ?_ hh.1
  · intro u
    convert ((((a u).sin.neg.fun_mul (b u)).fun_mul (b u)).fun_add
      ((a u).cos.fun_mul (c u))).fun_sub
        ((((d u).sin.neg.mul_const (π * 1)).mul_const (π * 1)).const_mul (P.p x)) using 1
    unfold jerk
    simp only [Pi.neg_apply]
    ring
  · intro u hu
    exact (hb (x,u) ⟨hx, hu.1, hu.2.trans hh.2⟩).trans (le_abs_self _)

lemma log_estimate {u : ℝ} (hu : |u - 1| ≤ 1 / 2) : |log u| ≤ 2 * |u - 1| := by
  have hv := abs_le.mp hu
  have h : 0 < u := by linarith
  have ht := log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [log_inv] at ht
  have he : u⁻¹ - 1 ≤ 2 * |u - 1| := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ h]
    nlinarith [abs_nonneg (u - 1), neg_le_abs (u - 1)]
  have hl := le_abs_self (u - 1)
  have hh := log_le_sub_one_of_pos h
  exact abs_le.mpr ⟨by linarith, by linarith [abs_nonneg (u - 1)]⟩

lemma domination : ∃ K : ℝ, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x ∈ Set.Icc (0 : ℝ) 2,
    ‖distortion P x h‖ ≤ K := by
  obtain ⟨C, hc, hb⟩ := chord_bound P
  have cp := continuous_iff_continuousAt.mpr fun x ↦ (P.dp x).continuousAt
  obtain ⟨y, _, hy⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr
    (by norm_num : (0 : ℝ) ≤ 2)) cp.continuousOn
  have hp := P.pos y
  let B := C / (P.p y * π / 2)
  have hB : 0 ≤ B := by unfold B; positivity
  have ht : Tendsto (fun h : ℝ => B * h ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun h : ℝ => B * h ^ 2) by fun_prop).continuousWithinAt
      (x := 0) (s := Set.Ioi 0) |>.tendsto
  have hs : Tendsto (fun h : ℝ => sinc (π * h)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (show Continuous (fun h : ℝ => sinc (π * h)) by fun_prop).continuousWithinAt
      (x := 0) (s := Set.Ioi 0) |>.tendsto
  refine ⟨2 * B, ?_⟩
  filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    hs.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1))]
    with h hh ht hs hu
  intro x hx
  have h₀ : 0 < h := hh
  change 1 / 2 < sinc (π * h) at hs
  rw [sinc_of_ne_zero (by positivity), lt_div_iff₀ (by positivity)] at hs
  have hl : 0 < sin (π * h) := lt_trans (by positivity) hs
  have hm : P.p y * π / 2 * h ≤ P.p x * sin (π * h) := by
    nlinarith [mul_le_mul_of_nonneg_left hs.le hp.le,
      mul_le_mul_of_nonneg_right (show P.p y ≤ P.p x from hy hx) hl.le]
  have hz := P.pos x
  have he : |sin (angle P x h) / (P.p x * sin (π * h)) - 1| ≤ B * h ^ 2 := by
    rw [div_sub_one (by positivity), abs_div, abs_of_pos (mul_pos hz hl),
      div_le_iff₀ (by positivity)]
    have hu₁ := hb x hx h ⟨h₀.le, le_of_lt hu⟩
    rw [Real.norm_eq_abs] at hu₁
    refine le_trans hu₁ ?_
    refine le_trans (b := B * h ^ 2 * (P.p y * π / 2 * h)) ?_
      (mul_le_mul_of_nonneg_left hm (by positivity))
    unfold B
    field_simp
    exact le_rfl
  rw [distortion, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos h₀ 2),
    div_le_iff₀ (by positivity)]
  exact (log_estimate (he.trans (le_of_lt ht))).trans (by linarith)

/-!
## B. Integrated trace
-/

lemma integrated_limit :
    Tendsto (fun h => ∫ x in (0 : ℝ)..2, distortion P x h) (𝓝[>] 0)
      (𝓝 (∫ x in (0 : ℝ)..2, localTerm P x / 6)) := by
  obtain ⟨K,hK⟩ := domination P
  have cf := continuous_iff_continuousAt.mpr fun x ↦ (P.dF x).continuousAt
  have cp := continuous_iff_continuousAt.mpr fun x ↦ (P.dp x).continuousAt
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := fun h x => distortion P x h) (fun _ => K) ?_ ?_ intervalIntegrable_const ?_
  · apply Eventually.of_forall
    intro h
    apply Measurable.aestronglyMeasurable
    unfold distortion angle
    fun_prop
  · filter_upwards [hK] with h hh
    apply Filter.Eventually.of_forall
    intro x hx
    exact hh x (by simpa [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 2)]
      using Set.uIoc_subset_uIcc hx)
  · apply Filter.Eventually.of_forall
    intro x _
    exact (log_limit P x).mono_left (nhdsWithin_mono _ fun _ hx ↦ ne_of_gt hx)

variable {M : Mirror} (D : M.Slice)

lemma trace_criterion (hm : Matches P D) :
    (∑' k, channel D k) = ((∫ y in (0 : ℝ)..2, bulk (P.p y) (P.q y)) +
      (ℏ : ℝ) * π / 24) / D.b ↔
    Tendsto (fun h => regulated D h -
      (ℏ : ℝ) / (8 * π) * (∫ x in (0 : ℝ)..2, distortion P x h) / D.b)
      (𝓝[>] 0) (𝓝 0) := by
  have ht := ((spectral_limit D (ultraviolet P D hm)).mono_left
    (nhdsWithin_mono _ (show Set.Ioi (0:ℝ) ⊆ {0}ᶜ from fun _ hx ↦ ne_of_gt hx))).sub
    (((integrated_limit P).const_mul ((ℏ : ℝ) / (8 * π))).div_const D.b)
  rw [integrated_coefficient] at ht
  exact ⟨fun h ↦ by rwa [h, sub_self] at ht, fun h ↦ sub_eq_zero.mp (tendsto_nhds_unique ht h)⟩

/-!
## C. Specialization to the pulse
-/

open MirrorPulse MirrorPulseWork

/-- Smooth extension of the outgoing pulse over the normalized coordinate. -/
def pulse : Lift where
  F x := path (x + 1) + 2
  p x := slope (x + 1)
  q x := curvature (x + 1)
  r x := third (x + 1)
  dF x := by
    simpa using ((path_deriv (x + 1)).comp x
      ((hasDerivAt_id' x).add_const 1)).add_const 2
  dp x := by
    simpa [Function.comp_def] using (slope_deriv (x + 1)).comp x ((hasDerivAt_id' x).add_const 1)
  dq x := by
    simpa [Function.comp_def] using
      (curvature_deriv (x + 1)).comp x ((hasDerivAt_id' x).add_const 1)
  cr := by unfold third; fun_prop
  pos x := MirrorConformal.slope_pos _
  period := by
    have h := MirrorConformal.sin_end
    unfold MirrorConformal.angle at h
    rw [show (2:ℝ) + 1 = 3 by norm_num]
    simp [path, h]
    ring
  slope := by
    have ht : 2 * π * (2 + 1 - 1) = 2 * π + 2 * π := by ring
    simp only [MirrorPulseWork.slope, ht, cos_add, cos_two_pi, sin_two_pi]
    simp
  curve := by
    have h := MirrorConformal.sin_end
    unfold MirrorConformal.angle at h
    rw [show (2:ℝ) + 1 = 3 by norm_num]
    simp [curvature, h]

lemma pulse_matches : Matches pulse out := by
  intro x hx
  rw [phase_eq x hx]
  simp [pulse, path]
  ring

lemma pulse_limit :
    Tendsto (fun h => (ℏ : ℝ) / (8 * π) *
      (∫ x in (0 : ℝ)..2, distortion pulse x h)) (𝓝[>] 0) (𝓝 MirrorConformal.target) := by
  have ht := (integrated_limit pulse).const_mul ((ℏ : ℝ) / (8 * π))
  rw [integrated_coefficient] at ht
  have he := intervalIntegral.integral_comp_add_right
    (fun x => bulk (slope x) (curvature x)) 1 (a := 0) (b := 2)
  rw [zero_add, show (2:ℝ) + 1 = 3 by norm_num] at he
  rw [← MirrorConformal.conformal_energy, ← he]
  exact ht

lemma pulse_criterion :
    (∑' k, channel out k) = MirrorConformal.target ↔
    Tendsto (fun h => regulated out h -
      (ℏ : ℝ) / (8 * π) * (∫ x in (0 : ℝ)..2, distortion pulse x h))
      (𝓝[>] 0) (𝓝 0) := by
  have ht := ((spectral_limit out MirrorPulse.ultraviolet).mono_left
    (nhdsWithin_mono _ (show Set.Ioi (0:ℝ) ⊆ {0}ᶜ from fun _ hx ↦ ne_of_gt hx))).sub pulse_limit
  exact ⟨fun h ↦ by rwa [h, sub_self] at ht, fun h ↦ sub_eq_zero.mp (tendsto_nhds_unique ht h)⟩

end
end QuantumMechanics.DynamicalCasimir.MirrorTrace
