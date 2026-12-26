/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.QuantumMechanics.MirrorAnomaly
public import Physlib.QuantumMechanics.MirrorUltraviolet
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Symmetric point splitting for smooth cavity phases

Two small-separation limits isolate the missing Fourier trace identity.

## i. Overview

An orientation-preserving lift over one output period determines a chord distortion
and a mode spectrum. We compute the local cubic distortion, integrate its coefficient
and remove the spectral regulator using absolute summability. Agreement of the two
limits requires a separate trace identity.

## ii. Key results

- `chord_limit` computes the symmetric splitting coefficient.
- `spectral_limit` passes through the sum over both mode indices.

## iii. Table of contents

- A. Symmetric splitting
- B. Integrated coefficient
- C. Spectral regulator

## iv. References

- None.
-/

@[expose] public section

namespace QuantumMechanics.DynamicalCasimir.MirrorSplit
open Real Filter Topology Mirror MirrorAnomaly MirrorUltraviolet Constants intervalIntegral
noncomputable section

/-!
## A. Symmetric splitting
-/

lemma cubic {f g k : ℝ → ℝ} {a : ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (k x) x) (hk : HasDerivAt k a 0)
    (h₀ : f 0 = 0) (h₁ : g 0 = 0) (h₂ : k 0 = 0) :
    Tendsto (fun h => f h / h ^ 3) (𝓝[≠] 0) (𝓝 (a / 6)) := by
  have ht : Tendsto (fun h => k h / h) (𝓝[≠] 0) (𝓝 a) := by
    simpa [hasDerivAt_iff_tendsto_slope_zero, h₂, div_eq_inv_mul] using hk
  have ht' : Tendsto (fun h => g h / (3 * h ^ 2)) (𝓝[≠] 0) (𝓝 (a / 6)) := by
    refine HasDerivAt.lhopital_zero_nhdsNE (Eventually.of_forall hg)
      (Eventually.of_forall fun x ↦ ((hasDerivAt_id' x).pow 2).const_mul 3) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have : x ≠ 0 := hx
      norm_num [this]
    · simpa only [h₁] using (hg 0).continuousAt.continuousWithinAt
        (s := ({0} : Set ℝ)ᶜ) |>.tendsto
    · simpa using (show Continuous (fun x : ℝ => 3 * x ^ 2) by fun_prop).continuousWithinAt
        (x := 0) (s := ({0} : Set ℝ)ᶜ) |>.tendsto
    · refine (ht.div_const 6).congr' (Eventually.of_forall fun x ↦ ?_)
      norm_num
      ring
  refine HasDerivAt.lhopital_zero_nhdsNE (Eventually.of_forall hf)
    (Eventually.of_forall fun x ↦ (hasDerivAt_id' x).pow 3) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have : x ≠ 0 := hx
    norm_num [this]
  · simpa only [h₀] using (hf 0).continuousAt.continuousWithinAt
      (s := ({0} : Set ℝ)ᶜ) |>.tendsto
  · simpa using (show Continuous (fun x : ℝ => x ^ 3) by fun_prop).continuousWithinAt
      (x := 0) (s := ({0} : Set ℝ)ᶜ) |>.tendsto
  · simpa using ht'

variable (P : Lift) (x : ℝ)

/-- Half the angular difference across the split. -/
def angle (h : ℝ) := π / 2 * (P.F (x + h) - P.F (x - h))

/-- Derivative in the separation coordinate. -/
def speedAt (h : ℝ) := π / 2 * (P.p (x + h) + P.p (x - h))

/-- Second derivative in the separation coordinate. -/
def accel (h : ℝ) := π / 2 * (P.q (x + h) - P.q (x - h))

lemma angle_deriv (h : ℝ) : HasDerivAt (angle P x) (speedAt P x h) h := by
  have d := hasDerivAt_id' h
  have a := (P.dF (x + h)).comp h (d.const_add x)
  have b := (P.dF (x - h)).comp h (d.const_sub x)
  simpa [speedAt, angle, Function.comp_def] using! ((a.fun_sub b).const_mul (π / 2))

lemma speed_deriv (h : ℝ) : HasDerivAt (speedAt P x) (accel P x h) h := by
  have d := hasDerivAt_id' h
  have a := (P.dp (x + h)).comp h (d.const_add x)
  have b := (P.dp (x - h)).comp h (d.const_sub x)
  simpa [speedAt, accel, Function.comp_def, sub_eq_add_neg] using!
    ((a.fun_add b).const_mul (π / 2))

lemma accel_deriv : HasDerivAt (accel P x) (π * P.r x) 0 := by
  have d := hasDerivAt_id' (0 : ℝ)
  have a := (P.dq (x + 0)).comp 0 (d.const_add x)
  have b := (P.dq (x - 0)).comp 0 (d.const_sub x)
  convert (a.fun_sub b).const_mul (π / 2) using 1
  all_goals first | rfl | simp; ring

/-- Local conformal coefficient in normalized coordinates. -/
def localTerm := P.r x / P.p x + π ^ 2 * (1 - P.p x ^ 2)

/-- Leading distortion of the chord relative to its local tangent. -/
lemma chord_limit :
    Tendsto (fun h => (sin (angle P x h) - P.p x * sin (π * h)) /
      h ^ 3 / (π * P.p x)) (𝓝[≠] 0) (𝓝 (localTerm P x / 6)) := by
  have d (h : ℝ) := (hasDerivAt_id' h).const_mul π
  have a (h : ℝ) := angle_deriv P x h
  have b (h : ℝ) := speed_deriv P x h
  have hf (h : ℝ) := (a h).sin.fun_sub ((d h).sin.const_mul (P.p x))
  have hg (h : ℝ) := ((a h).cos.fun_mul (b h)).fun_sub
    (((d h).cos.mul_const (π * 1)).const_mul (P.p x))
  have hk := ((((a 0).sin.neg.fun_mul (b 0)).fun_mul (b 0)).fun_add
    ((a 0).cos.fun_mul (accel_deriv P x))).fun_sub
      ((((d 0).sin.neg.mul_const (π * 1)).mul_const (π * 1)).const_mul (P.p x))
  have hh := cubic hf hg hk (by simp [angle]) (by simp [angle, speedAt]; ring)
    (by simp [angle, accel])
  have hp := P.pos x
  convert hh.div_const (π * P.p x) using 2
  simp only [localTerm, angle, speedAt, accel, add_zero, sub_zero, sub_self,
    mul_zero, sin_zero, cos_zero]
  field_simp
  ring

/-- Logarithmic distortion of a pair of rays, divided by squared half-separation. -/
def distortion (h : ℝ) := log (sin (angle P x h) / (P.p x * sin (π * h))) / h ^ 2

lemma log_limit : Tendsto (distortion P x) (𝓝[≠] 0) (𝓝 (localTerm P x / 6)) := by
  let R := fun h => sin (angle P x h) / (P.p x * sin (π * h))
  have hs : Tendsto (fun h => sinc (π * h)) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    simpa using (show Continuous (fun h => sinc (π * h)) by fun_prop).continuousWithinAt
      (x := 0) (s := ({0} : Set ℝ)ᶜ) |>.tendsto
  have hq : Tendsto (fun h => (R h - 1) / h ^ 2) (𝓝[≠] 0) (𝓝 (localTerm P x / 6)) := by
    have hh := (chord_limit P x).div hs one_ne_zero
    rw [div_one] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hs.eventually_ne one_ne_zero] with h h₀ hn
    have hne : h ≠ 0 := h₀
    have hp := P.pos x
    simp only [Pi.div_apply]
    rw [sinc_of_ne_zero (mul_ne_zero pi_ne_zero hne)] at hn ⊢
    have hz := (div_ne_zero_iff.mp hn).1
    unfold R
    field_simp
  have ht : Tendsto R (𝓝[≠] 0) (𝓝 1) := by
    have ht := (hq.mul ((show Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) from
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).pow 2)).add_const 1
    norm_num at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [div_mul_cancel₀ _ (pow_ne_zero _ (show h ≠ 0 from hh)), sub_add_cancel]
  have hd := (continuousAt_dslope_same.mpr
    (Real.hasDerivAt_log one_ne_zero).differentiableAt).tendsto.comp ht
  rw [dslope_same, (Real.hasDerivAt_log one_ne_zero).deriv, inv_one] at hd
  have hm := hq.mul hd
  rw [mul_one] at hm
  refine hm.congr' (Eventually.of_forall fun h ↦ ?_)
  change (R h - 1) / h ^ 2 * dslope log 1 (R h) = log (R h) / h ^ 2
  rw [div_mul_eq_mul_div, ← smul_eq_mul, sub_smul_dslope, log_one, sub_zero]

/-!
## B. Integrated coefficient
-/

/-- Integrating the local coefficient gives exactly the dimensionless conformal excess. -/
lemma integrated_coefficient :
    (ℏ : ℝ) / (8 * π) * (∫ x in (0 : ℝ)..2, localTerm P x / 6) =
      (∫ x in (0 : ℝ)..2, bulk (P.p x) (P.q x)) + (ℏ : ℝ) * π / 24 := by
  have cp := continuous_iff_continuousAt.mpr fun x ↦ (P.dp x).continuousAt
  have cq := continuous_iff_continuousAt.mpr fun x ↦ (P.dq x).continuousAt
  have cr := P.cr
  have nz : ∀ x, P.p x ≠ 0 := fun x ↦ (P.pos x).ne'
  let d := fun x => (P.r x * P.p x - P.q x * P.q x) / P.p x ^ 2
  have cd : Continuous d :=
    ((cr.mul cp).sub (cq.mul cq)).div (cp.pow 2) (fun x ↦ pow_ne_zero _ (nz x))
  have he : (∫ x in (0 : ℝ)..2, d x) = 0 := by
    rw [integral_eq_sub_of_hasDerivAt (f := fun x => P.q x / P.p x)
      (fun x _ ↦ (P.dq x).fun_div (P.dp x) (nz x)) (cd.intervalIntegrable _ _),
      P.curve, P.slope, sub_self]
  have cb : Continuous (fun x => bulk (P.p x) (P.q x)) := by unfold bulk; fun_prop
  have ht : (∫ _ in (0 : ℝ)..2, (ℏ : ℝ) * π / 48) = (ℏ : ℝ) * π / 24 := by
    rw [integral_const, smul_eq_mul]
    ring
  have h := integral_add (μ := MeasureTheory.volume) (cb.intervalIntegrable 0 2)
    (intervalIntegrable_const (c := (ℏ : ℝ) * π / 48))
  rw [← ht, ← h, ← integral_const_mul]
  have hc := (cb.add (continuous_const (y := (ℏ : ℝ) * π / 48))).intervalIntegrable
    (μ := MeasureTheory.volume) 0 2
  have hd := integral_add hc ((cd.const_mul ((ℏ : ℝ) / (48 * π))).intervalIntegrable 0 2)
  simp only [Pi.add_apply, integral_const_mul, he, mul_zero, add_zero] at hd
  rw [← hd]
  apply integral_congr
  intro y _
  dsimp only [bulk, localTerm, d]
  have hy := nz y
  field_simp
  ring

/-!
## C. Spectral regulator
-/

variable {M : Mirror} (D : M.Slice)

/-- Angular phase per unit separation on the normalized interval. -/
def freq (i : ℕ) := ((i : ℝ) + 1) * π

/-- Spectral energy averaged with the symmetric separation factor. -/
def regulated (h : ℝ) :=
  ∑' k : ℕ × ℕ, channel D k * sinc (freq k.1 * h) ^ 2

lemma spectral_limit (hs : Summable (channel D)) :
    Tendsto (regulated D) (𝓝[≠] 0) (𝓝 (∑' k, channel D k)) := by
  have hc : Continuous (regulated D) := by
    apply continuous_tsum _ hs
    · intro k h
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (channel_nonneg D k), abs_pow]
      exact mul_le_of_le_one_right (channel_nonneg D k)
        (pow_le_one₀ (abs_nonneg _) (abs_sinc_le_one _))
    · intro k
      fun_prop
  simpa [regulated] using hc.continuousWithinAt (x := 0) (s := ({0} : Set ℝ)ᶜ) |>.tendsto

/-- Cosine differences implement the same regulator away from zero. -/
lemma regulator_eq (h : ℝ) (hn : h ≠ 0) :
    regulated D h = ∑' k : ℕ × ℕ, channel D k *
      ((1 - cos (2 * (freq k.1 * h))) / (2 * (freq k.1 * h) ^ 2)) := by
  apply tsum_congr
  intro k
  have hp : freq k.1 * h ≠ 0 := mul_ne_zero (by unfold freq; positivity) hn
  rw [sinc_of_ne_zero hp, cos_two_mul']
  field_simp
  have := sin_sq_add_cos_sq (freq k.1 * h)
  grind

/-- Criterion for the smooth sum rule. Only the trace comparison remains after
the spectral and local limits have been evaluated separately. -/
lemma sum_rule_iff (hm : Matches P D) :
    (∑' k, channel D k) = ((∫ y in (0 : ℝ)..2, bulk (P.p y) (P.q y)) +
      (ℏ : ℝ) * π / 24) / D.b ↔
    Tendsto (regulated D) (𝓝[≠] 0)
      (𝓝 ((ℏ : ℝ) / (8 * π) * (∫ y in (0 : ℝ)..2, localTerm P y / 6) / D.b)) := by
  rw [integrated_coefficient]
  have h := spectral_limit D (ultraviolet P D hm)
  exact ⟨fun he ↦ he ▸ h, fun ht ↦ tendsto_nhds_unique h ht⟩

end
end QuantumMechanics.DynamicalCasimir.MirrorSplit
