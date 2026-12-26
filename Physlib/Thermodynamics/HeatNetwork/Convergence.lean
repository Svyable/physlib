/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.Thermodynamics.HeatNetwork
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Spectral-gap certificate for finite heat balances

## i. Overview

The heat-balance equation conserves the capacity-weighted temperature mean. A Rayleigh lower
bound on mean-zero temperature deviations therefore implies exponential decay of the quadratic
deviation. This is a conditional estimate for an actual differentiable trajectory, not a
construction of solutions or a proof of positive gap from connectivity.

## ii. Key results

- `HeatNetwork.heat_eq_initial`: total heat is time independent.
- `HeatNetwork.deviation_le_exp`: exponential decay at twice the Rayleigh gap.

## iii. Table of contents

- A. Mean and gap
- B. Conservation and exponential decay

## iv. References

The finite conductive heat-balance model and quadratic identity are in
`Physlib.Thermodynamics.HeatNetwork`.
-/

@[expose] public section

open scoped BigOperators

namespace Thermodynamics.HeatNetwork

variable {ι : Type*} [Fintype ι] (N : HeatNetwork ι)

noncomputable section

/-! ## A. Mean and gap -/

/-- The capacity-weighted mean temperature. -/
def mean (T : ι → ℝ) : ℝ := N.heat T / ∑ i, N.capacity i

/-- A Rayleigh lower bound on mean-zero temperature vectors.
The denominator of the Rayleigh quotient is twice the quadratic deviation. -/
def HasGap (gap : ℝ) : Prop :=
  ∀ T : ι → ℝ, N.heat T = 0 → 2 * gap * N.deviation 0 T ≤ N.dissipation T

/-- The sum of positive heat capacities on a nonempty network is positive. -/
lemma sum_capacity_pos [Nonempty ι] : 0 < ∑ i, N.capacity i :=
  Finset.sum_pos (fun i _ ↦ N.capacity_pos i) Finset.univ_nonempty

/-- Subtracting a common temperature changes total heat by its capacity-weighted amount. -/
lemma heat_sub_ref (r : ℝ) (T : ι → ℝ) :
    N.heat (fun i ↦ T i - r) = N.heat T - (∑ i, N.capacity i) * r := by
  simp only [heat, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]

/-- Centering temperatures at their weighted mean gives zero total heat. -/
lemma heat_sub_mean_eq_zero [Nonempty ι] (T : ι → ℝ) :
    N.heat (fun i ↦ T i - N.mean T) = 0 := by
  rw [N.heat_sub_ref, mean]
  field_simp [N.sum_capacity_pos.ne']
  ring

/-- Dissipation depends only on pairwise differences. -/
lemma dissipation_sub_ref (r : ℝ) (T : ι → ℝ) :
    N.dissipation (fun i ↦ T i - r) = N.dissipation T := by
  unfold dissipation
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Centering a temperature vector is equivalent to shifting the deviation reference. -/
lemma deviation_zero_sub_ref (r : ℝ) (T : ι → ℝ) :
    N.deviation 0 (fun i ↦ T i - r) = N.deviation r T := by
  simp only [deviation, sub_zero]

/-! ## B. Conservation and exponential decay -/

/-- An actual trajectory satisfying the balance law at every time has constant total heat. -/
lemma heat_eq_initial {T : ℝ → ι → ℝ} {v : ℝ → ι → ℝ}
    (h : ∀ t, N.IsHeatBalanceAt T (v t) t) (t : ℝ) :
    N.heat (T t) = N.heat (T 0) :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (N.hasDerivAt_heat (h s)).differentiableAt)
    (fun s ↦ (N.hasDerivAt_heat (h s)).deriv) t 0

/-- Exponential decay of the energy deviation from the conserved mean under a Rayleigh gap. -/
lemma deviation_le_exp [Nonempty ι] {T : ℝ → ι → ℝ} {v : ℝ → ι → ℝ}
    (h : ∀ t, N.IsHeatBalanceAt T (v t) t) {gap : ℝ} (hgap : N.HasGap gap)
    {t : ℝ} (ht : 0 ≤ t) :
    N.deviation (N.mean (T 0)) (T t) ≤
      Real.exp (-(2 * gap * t)) * N.deviation (N.mean (T 0)) (T 0) := by
  let r := N.mean (T 0)
  have hm (s : ℝ) : N.mean (T s) = r := by
    simp only [mean, r, N.heat_eq_initial h s]
  have hgap' (s : ℝ) : 2 * gap * N.deviation r (T s) ≤ N.dissipation (T s) := by
    have hc : N.heat (fun i ↦ T s i - r) = 0 := by
      rw [← hm s]
      exact N.heat_sub_mean_eq_zero (T s)
    have hg := hgap _ hc
    rw [N.deviation_zero_sub_ref, N.dissipation_sub_ref] at hg
    exact hg
  let F (s : ℝ) := Real.exp (2 * gap * s) * N.deviation r (T s)
  have hd (s : ℝ) : HasDerivAt F
      (Real.exp (2 * gap * s) * (2 * gap * N.deviation r (T s) - N.dissipation (T s))) s := by
    have he : HasDerivAt (fun u : ℝ ↦ Real.exp (2 * gap * u))
        (Real.exp (2 * gap * s) * (2 * gap)) s := by
      simpa only [Function.comp_def, id_eq, mul_one] using
        (Real.hasDerivAt_exp (2 * gap * s)).comp s ((hasDerivAt_id s).const_mul (2 * gap))
    convert he.mul (N.hasDerivAt_deviation r (h s)) using 1
    ring
  have ha : Antitone F := antitone_of_deriv_nonpos
    (fun s ↦ (hd s).differentiableAt) (fun s ↦ by
      rw [(hd s).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hgap' s)))
  have hb : F t ≤ N.deviation r (T 0) := by
    simpa [F] using ha ht
  change N.deviation r (T t) ≤ _
  calc
    N.deviation r (T t) = Real.exp (-(2 * gap * t)) * F t := by
      unfold F
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le

end

end Thermodynamics.HeatNetwork
