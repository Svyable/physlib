/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.QuantumMechanics.MirrorTrace

/-!
# Fourier projection of the reflected mirror phase

## i. Overview

Integrate one angular harmonic of the chord kernel over the two endpoints.
This recovers a nonnegative squared coefficient, with no choice of logarithm
and no interchange of an infinite series across a diagonal singularity.

## ii. Key results

- `projection_eq` factors the double integral.
- `trace_series` identifies the absolutely convergent projected series.

## iii. Table of contents

- A. Projection
- B. Trace series

## iv. References

- None.
-/

@[expose] public section

namespace QuantumMechanics.DynamicalCasimir.MirrorProjection
open Real Mirror MirrorSplit MirrorUltraviolet Constants MeasureTheory
noncomputable section

/-!
## A. Projection
-/

variable (P : Lift)

/-- Joint Fourier coefficient of the normalized phase difference. -/
def projection (i j : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..2, ∫ y in (0 : ℝ)..2,
    cos ((((i : ℝ) + 1) * (x - y) + ((j : ℝ) + 1) * (P.F x - P.F y)) * π)

lemma projection_eq (i j : ℕ) :
    projection P i j = ‖∫ x in (0 : ℝ)..2, osc P i j x‖ ^ 2 := by
  let μ := volume.restrict (Set.Ioc (0 : ℝ) 2)
  let f := osc P i j
  have cf := continuous_iff_continuousAt.mpr fun x ↦ (P.dF x).continuousAt
  have cc : Continuous f := by unfold f osc; fun_prop
  have ri (g : ℝ → ℂ) (hg : Continuous g) :
      (∫ x, (g x).re ∂μ) = (∫ x, g x ∂μ).re :=
    integral_re (hg.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  unfold projection
  simp only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2)]
  let z := ∫ x, f x ∂μ
  refine Eq.trans (b := ∫ x, (f x * starRingEnd ℂ z).re ∂μ) ?_ ?_
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [z]
    rw [← integral_conj, ← integral_const_mul, ← ri _ (by fun_prop)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    unfold f osc
    rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_ofReal_mul_I_re]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 2
    push_cast
    ring
  · rw [ri _ (by fun_prop), integral_mul_const]
    change (z * starRingEnd ℂ z).re = ‖z‖ ^ 2
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-!
## B. Trace series
-/

variable {M : Mirror} (D : M.Slice)

/-- Contribution of one positive frequency pair at separation `h`. -/
def term (h : ℝ) (k : ℕ × ℕ) :=
  projection P k.1 k.2 / ((k.2 : ℝ) + 1) * (1 - cos (2 * (freq k.1 * h)))

lemma channel_eq (hm : Matches P D) (h : ℝ) (k : ℕ × ℕ) :
    (ℏ : ℝ) * term P h k = 8 * π * D.b * h ^ 2 *
      (channel D k * sinc (freq k.1 * h) ^ 2) := by
  rcases k with ⟨i,j⟩
  by_cases hh : h = 0
  · simp [term, hh]
  unfold term channel
  dsimp only
  rw [projection_eq, beta_eq P D hm, norm_mul, mul_pow, norm_div, norm_div, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _), Real.norm_of_nonneg (sqrt_nonneg _),
    div_pow, div_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  norm_num only [Complex.norm_ofNat]
  rw [show ∀ a : ℝ, cos (2 * a) = 1 - 2 * sin a ^ 2 by
    intro a; rw [cos_two_mul']; linarith [sin_sq_add_cos_sq a],
    sinc_of_ne_zero (by unfold freq; positivity)]
  have hp := D.pos
  unfold frequency freq
  field_simp
  ring

lemma trace_series (hm : Matches P D) (h : ℝ) :
    HasSum (term P h) (8 * π * D.b * h ^ 2 / (ℏ : ℝ) * regulated D h) := by
  have hs : Summable (fun k : ℕ × ℕ => channel D k * sinc (freq k.1 * h) ^ 2) := by
    apply Summable.of_nonneg_of_le _ _ (ultraviolet P D hm)
    · intro k
      exact mul_nonneg (channel_nonneg D k) (sq_nonneg _)
    · intro k
      exact mul_le_of_le_one_right (channel_nonneg D k)
        (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_sinc_le_one _))
  refine (hs.hasSum.mul_left (8 * π * D.b * h ^ 2 / (ℏ : ℝ))).congr_fun ?_
  intro k
  have hn := ℏ_pos
  have he := channel_eq P D hm h k
  field_simp
  rw [mul_comm h (freq k.1)]
  nlinarith only [he]

open Filter Topology

/-- The Fourier reconstruction problem at arbitrarily small positive separations. -/
def Reconstructs : Prop :=
  ∃ᶠ h in 𝓝[>] (0 : ℝ), (∑' k, term P h k) =
    h ^ 2 * (∫ x in (0 : ℝ)..2, distortion P x h)

lemma energy_of_reconstruction (hm : Matches P D) (hr : Reconstructs P) :
    (∑' k, channel D k) = ((∫ x in (0 : ℝ)..2, MirrorAnomaly.bulk (P.p x) (P.q x)) +
      (ℏ : ℝ) * π / 24) / D.b := by
  have hs := (spectral_limit D (ultraviolet P D hm)).mono_left
    (nhdsWithin_mono _ (show Set.Ioi (0:ℝ) ⊆ {0}ᶜ from fun _ hx ↦ ne_of_gt hx))
  have hl := ((MirrorTrace.integrated_limit P).const_mul ((ℏ : ℝ) / (8 * π))).div_const D.b
  rw [integrated_coefficient] at hl
  apply tendsto_nhds_unique_of_frequently_eq hs hl
  unfold Reconstructs at hr
  refine (hr.and_eventually self_mem_nhdsWithin).mono ?_
  rintro h ⟨he, hh⟩
  have hp := D.pos
  have h₀ : 0 < h := hh
  have hn := ℏ_pos
  rw [(trace_series P D hm h).tsum_eq] at he
  field_simp at he ⊢
  nlinarith only [he]

/-- Recover the closed pulse value from the same reconstruction problem. -/
lemma pulse_of_reconstruction (hr : Reconstructs MirrorTrace.pulse) :
    (∑' k, channel MirrorPulse.out k) = MirrorConformal.target := by
  have he := energy_of_reconstruction _ _ MirrorTrace.pulse_matches hr
  have ht := intervalIntegral.integral_comp_add_right
    (fun x => MirrorAnomaly.bulk (MirrorPulseWork.slope x) (MirrorAnomaly.curvature x))
    1 (a := 0) (b := 2)
  rw [zero_add, show (2:ℝ) + 1 = 3 by norm_num] at ht
  rw [← MirrorConformal.conformal_energy, ← ht]
  rw [show MirrorPulse.out.b = 1 from rfl, div_one] at he
  exact he

end
end QuantumMechanics.DynamicalCasimir.MirrorProjection
