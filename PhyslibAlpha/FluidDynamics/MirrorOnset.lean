/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.FluidDynamics.MirrorGrowth
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!

# Mirror growth near marginality

The density of slow particles determines the first order growth coefficient.

## i. Overview

Write d for the fractional distance above the pressure threshold, namely
one minus Q times (M + 2P) divided by twice P squared. Positive growth g solves
`response μ g = 1 - d`. Rescaling velocity by g resolves a shrinking resonant
layer. The resulting integrand admits an integrable majorant independent of g.
The velocity law is fixed while the pressure threshold is approached.

## ii. Key results

- `FluidDynamics.MirrorGrowth.onset_slope` evaluates the one sided response slope.
- `FluidDynamics.MirrorGrowth.rate_limit` inverts it along any sequence of growing modes.

## iii. Table of contents

- A. Resonant rescaling
- B. Inverting the response

## iv. References

* E. A. Kuznetsov, T. Passot and P. L. Sulem, Dynamical model for nonlinear mirror modes
  near threshold. [ref: kuznetsov_mirror_2007]
-/

@[expose] public noncomputable section

namespace FluidDynamics.MirrorGrowth

open MeasureTheory Filter Set Real
open scoped Topology

/-!

## A. Resonant rescaling

-/

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {ρ : ℝ → ℝ}

private lemma rescale (hd : μ = volume.withDensity (fun v => ENNReal.ofReal (ρ v)))
    (hc : Continuous ρ) (hn : ∀ v, 0 ≤ ρ v) {g : ℝ} (hg : 0 < g) :
    (1 - response μ g) / g = ∫ x, ρ (g * x) * (1 + x ^ 2)⁻¹ := by
  have hi : Integrable (weight g) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (show Measurable (weight g) by unfold weight; fun_prop).aestronglyMeasurable ?_
    filter_upwards with v
    unfold weight
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by nlinarith) (by positivity)
  have hu : (1 : ℝ) - response μ g = ∫ v, 1 - weight g v ∂μ := by
    rw [integral_sub (integrable_const _) hi]
    simp [response]
  rw [hu, hd, integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul]
  rw [div_eq_inv_mul, ← abs_of_pos (inv_pos.mpr hg), ← smul_eq_mul,
    ← Measure.integral_comp_mul_left]
  apply integral_congr_ae
  filter_upwards with x
  congr 1
  unfold weight
  have h : 0 < g ^ 2 + (g * x) ^ 2 := by positivity
  field_simp
  ring

/-- The leading deficit is π times the density at zero times the growth rate. -/
lemma onset_slope (hd : μ = volume.withDensity (fun v => ENNReal.ofReal (ρ v)))
    (hc : Continuous ρ) (hn : ∀ v, 0 ≤ ρ v) {C : ℝ} (hb : ∀ v, ρ v ≤ C) :
    Tendsto (fun g => (1 - response μ g) / g) (𝓝[>] 0) (𝓝 (ρ 0 * π)) := by
  have h : Continuous (fun g : ℝ => ∫ x, ρ (g * x) * (1 + x ^ 2)⁻¹) := by
    refine continuous_of_dominated (bound := fun x => C * (1 + x ^ 2)⁻¹)
      (fun g => (show Continuous (fun x : ℝ => ρ (g * x) * (1 + x ^ 2)⁻¹) by
        fun_prop (disch := intro x; positivity)).aestronglyMeasurable) ?_
      (integrable_inv_one_add_sq.const_mul C) ?_
    · intro g
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hn _) (by positivity))]
      exact mul_le_mul_of_nonneg_right (hb _) (by positivity)
    · filter_upwards with x
      fun_prop
  have ht := h.continuousWithinAt (s := Ioi 0) (x := 0)
  simp only [ContinuousWithinAt, zero_mul, integral_const_mul, integral_univ_inv_one_add_sq] at ht
  exact ht.congr' (eventually_mem_nhdsWithin.mono fun _ hg => (rescale hd hc hn hg).symm)

/-!

## B. Inverting the response

-/

/-- The growth rate divided by the fractional threshold excess tends to the
reciprocal resonant coefficient. No prior convergence of the rates is assumed. -/
lemma rate_limit (hd : μ = volume.withDensity (fun v => ENNReal.ofReal (ρ v)))
    (hc : Continuous ρ) (hn : ∀ v, 0 ≤ ρ v) {C : ℝ} (hb : ∀ v, ρ v ≤ C)
    (hp : 0 < ρ 0) (hμ : ∀ᵐ v ∂μ, v ≠ 0)
    {d g : ℕ → ℝ} (ht : Tendsto d atTop (𝓝 0)) (hg : ∀ n, 0 < g n)
    (he : ∀ n, response μ (g n) = 1 - d n) :
    Tendsto (fun n => g n / d n) atTop (𝓝 ((ρ 0 * π)⁻¹)) := by
  have hz : response μ 0 = 1 := by
    have e : weight 0 =ᵐ[μ] fun _ => 1 := by
      filter_upwards [hμ] with v hv
      simp [weight, hv]
    rw [response, integral_congr_ae e]
    simp
  have hs := decreasing μ hμ
  have hlim : Tendsto g atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨fun a ha =>
      Eventually.of_forall fun n => ha.trans (hg n), ?_⟩, Eventually.of_forall hg⟩
    intro b h
    have hlt : response μ b < 1 := (hs le_rfl h.le h).trans_eq hz
    filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.mpr hlt))] with n hdn
    exact lt_of_not_ge fun hge => by
      have := hs.antitoneOn h.le (hg n).le hge
      linarith [he n]
  have hl := ((onset_slope hd hc hn hb).comp hlim).inv₀ (mul_pos hp pi_pos).ne'
  simpa only [Function.comp_def, he, sub_sub_cancel, inv_div] using hl

end FluidDynamics.MirrorGrowth
