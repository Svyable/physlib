/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.Thermodynamics.HeatNetwork.EulerConvergence
public import Physlib.Thermodynamics.HeatNetwork.ConnectivityExamples
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Variable-step discrete heat convergence

## i. Overview

A strictly positive uniform Euler diagonal margin gives a quantitative quadratic
dissipation estimate, even when the nonnegative time increments approach zero.
The existing connected-network Rayleigh gap turns the estimate into exponential
decay in cumulative time rather than step count.

If the sum of the increments diverges, the actual discrete recurrence converges
to the initial capacity-weighted mean. A finite-total-time counterexample on the
native connected two-body network shows that a uniform positive diagonal margin
and positive increments alone do not suffice. The divergence condition is a
sufficient universal guarantee, not a necessary condition for every individual
trajectory (a finite sequence can already reach equilibrium).

No approximation of a continuous differential equation is asserted.

## ii. Key results

- `deviation_euler_margin_le`: one-step quadratic dissipation.
- `variable_euler_deviation_le_exp`: decay in cumulative time.
- `variable_euler_tendsto_mean`: convergence of actual variable-step trajectories.
- `Examples.finiteTime_no_consensus`: finite-total-time connected counterexample.

## iii. Table of contents

- A. Quadratic Euler defect
- B. Cumulative-time decay and convergence
- C. Finite-total-time control

## iv. References

The native heat network, exact Euler matrix and Rayleigh gap interfaces in
`Physlib.Thermodynamics.HeatNetwork`.
The only additional analytic argument is finite weighted Cauchy--Schwarz.
-/

@[expose] public section

open scoped Matrix BigOperators
open Finset Filter Topology

namespace Thermodynamics.HeatNetwork

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (N : HeatNetwork ι)

/-! ## A. Quadratic Euler defect -/

private lemma euler_rate_inflow (T : ι → ℝ) (i : ι) :
    ∑ j, N.eulerRate i j * (T j - T i) = N.inflow T i / N.capacity i := by
  rw [inflow, sum_div]
  apply sum_congr rfl
  intro j _
  by_cases he : j = i
  · subst j
    simp [eulerRate]
  · rw [eulerRate, ite_eq_right he]
    ring

private lemma capacity_rate_sq (T : ι → ℝ) (i : ι) :
    N.capacity i * (∑ j, N.eulerRate i j * (T j - T i) ^ 2) =
      ∑ j, N.conductance i j * (T i - T j) ^ 2 := by
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases he : j = i
  · subst j
    simp [eulerRate]
  · rw [eulerRate, ite_eq_right he]
    field_simp [(N.capacity_pos i).ne']
    ring

/-- Weighted Cauchy--Schwarz bounds the squared physical-coordinate temperature rate. -/
lemma inflow_sq_le_exitRate (T : ι → ℝ) (i : ι) :
    (N.inflow T i / N.capacity i) ^ 2 ≤
      N.exitRate i * ∑ j, N.eulerRate i j * (T j - T i) ^ 2 := by
  rw [← N.euler_rate_inflow, exitRate]
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (f := fun j => N.eulerRate i j)
    (g := fun j => N.eulerRate i j * (T j - T i) ^ 2)
  · intro j _
    exact N.eulerRate_nonneg i j
  · intro j _
    exact mul_nonneg (N.eulerRate_nonneg i j) (sq_nonneg _)
  · intro j _
    exact le_of_eq (by ring)

/-- The exact finite-step change of the weighted quadratic deviation.
The final nonnegative quadratic term is the Euler defect. -/
lemma deviation_euler_eq (r h : ℝ) (T : ι → ℝ) :
    N.deviation r (N.eulerKernel h *ᵥ T) =
      N.deviation r T - h * N.dissipation T +
        (1 / 2) * ∑ i, N.capacity i * (h * (N.inflow T i / N.capacity i)) ^ 2 := by
  have he : N.deviation r (N.eulerKernel h *ᵥ T) =
      N.deviation r T + h * (∑ i, (T i - r) * N.inflow T i) +
        (1 / 2) * ∑ i, N.capacity i * (h * (N.inflow T i / N.capacity i)) ^ 2 := by
    unfold deviation
    simp only [N.eulerKernel_mulVec]
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    field_simp [(N.capacity_pos i).ne']
    ring
  rw [he, N.sum_deviation_mul_inflow]
  ring

omit [DecidableEq ι] in
/-- Quadratic deviation cannot be negative. -/
lemma euler_deviation_nonneg (r : ℝ) (T : ι → ℝ) : 0 ≤ N.deviation r T :=
  sum_nonneg (fun i _ => mul_nonneg (div_nonneg (N.capacity_pos i).le (by norm_num))
    (sq_nonneg _))

/-- A uniform diagonal margin eta makes the actual Euler defect at most
(1 - eta) times the nominal dissipation spend. -/
lemma euler_defect_le (h eta : ℝ) (hh : 0 ≤ h)
    (hm : ∀ i, h * N.exitRate i ≤ 1 - eta) (T : ι → ℝ) :
    (∑ i, N.capacity i * (h * (N.inflow T i / N.capacity i)) ^ 2) ≤
      h * (1 - eta) * ∑ i, ∑ j, N.conductance i j * (T i - T j) ^ 2 := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  let W := ∑ j, N.eulerRate i j * (T j - T i) ^ 2
  have hW : 0 ≤ W := sum_nonneg (fun j _ =>
    mul_nonneg (N.eulerRate_nonneg i j) (sq_nonneg _))
  calc
    _ = (h ^ 2 * N.capacity i) * (N.inflow T i / N.capacity i) ^ 2 := by ring
    _ ≤ (h ^ 2 * N.capacity i) * (N.exitRate i * W) :=
      mul_le_mul_of_nonneg_left (N.inflow_sq_le_exitRate T i)
        (mul_nonneg (sq_nonneg h) (N.capacity_pos i).le)
    _ = (h * N.exitRate i) * (h * N.capacity i * W) := by ring
    _ ≤ (1 - eta) * (h * N.capacity i * W) :=
      mul_le_mul_of_nonneg_right (hm i)
        (mul_nonneg (mul_nonneg hh (N.capacity_pos i).le) hW)
    _ = h * (1 - eta) * ∑ j, N.conductance i j * (T i - T j) ^ 2 := by
      rw [← N.capacity_rate_sq T i]
      dsimp [W]
      ring

/-- The uniform diagonal margin yields a one-step quadratic dissipation inequality. -/
lemma deviation_euler_margin_le (r h eta : ℝ) (hh : 0 ≤ h)
    (hm : ∀ i, h * N.exitRate i ≤ 1 - eta) (T : ι → ℝ) :
    N.deviation r (N.eulerKernel h *ᵥ T) ≤
      N.deviation r T - eta * h * N.dissipation T := by
  rw [N.deviation_euler_eq]
  have hd := N.euler_defect_le h eta hh hm T
  unfold dissipation
  nlinarith only [hd]

/-! ## B. Cumulative-time decay and convergence -/

variable [Nonempty ι]

omit [DecidableEq ι] in
/-- The native mean-zero Rayleigh gap controls the deviation about the actual weighted mean. -/
lemma gap_mean_deviation_le (g : ℝ) (hg : N.HasGap g) (T : ι → ℝ) :
    2 * g * N.deviation (N.mean T) T ≤ N.dissipation T := by
  have hh := hg (fun i => T i - N.mean T) (N.heat_sub_mean_eq_zero T)
  rwa [N.deviation_zero_sub_ref, N.dissipation_sub_ref] at hh

/-- An Euler step's deviation is bounded by an exponential factor in that step's increment. -/
lemma deviation_euler_gap_le_exp (h eta g : ℝ) (hh : 0 ≤ h) (hη : 0 < eta)
    (hm : ∀ i, h * N.exitRate i ≤ 1 - eta) (hg : N.HasGap g) (T : ι → ℝ) :
    N.deviation (N.mean T) (N.eulerKernel h *ᵥ T) ≤
      Real.exp (-(2 * eta * g * h)) * N.deviation (N.mean T) T := by
  have hD := N.deviation_euler_margin_le (N.mean T) h eta hh hm T
  have hG := mul_le_mul_of_nonneg_left (N.gap_mean_deviation_le g hg T) (mul_nonneg hη.le hh)
  have hlin : N.deviation (N.mean T) (N.eulerKernel h *ᵥ T) ≤
      (1 - 2 * eta * g * h) * N.deviation (N.mean T) T := by
    nlinarith only [hD, hG]
  refine hlin.trans (mul_le_mul_of_nonneg_right ?_ (N.euler_deviation_nonneg _ _))
  have he := Real.add_one_le_exp (-(2 * eta * g * h))
  linarith only [he]

omit [Nonempty ι] in
/-- The actual variable-step recurrence preserves total capacity-weighted heat. -/
lemma variable_euler_heat (h : ℕ → ℝ) (T : ℕ → ι → ℝ)
    (ht : ∀ n i, T (n + 1) i = T n i + h n * (N.inflow (T n) i / N.capacity i)) :
    ∀ n, N.heat (T n) = N.heat (T 0) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : T (n + 1) = N.eulerKernel (h n) *ᵥ T n := by
      funext i
      rw [ht, N.eulerKernel_mulVec]
    rw [he, N.heat_eulerKernel, ih]

/-- Decay of the actual variable-step trajectory is measured in cumulative time. -/
lemma variable_euler_deviation_le_exp (h : ℕ → ℝ) (hh : ∀ n, 0 ≤ h n)
    (eta g : ℝ) (hη : 0 < eta) (hm : ∀ n i, h n * N.exitRate i ≤ 1 - eta)
    (hg : N.HasGap g) (T : ℕ → ι → ℝ)
    (ht : ∀ n i, T (n + 1) i = T n i + h n * (N.inflow (T n) i / N.capacity i)) :
    ∀ n, N.deviation (N.mean (T 0)) (T n) ≤
      Real.exp (-(2 * eta * g * ∑ k ∈ range n, h k)) * N.deviation (N.mean (T 0)) (T 0) := by
  have hmean (n : ℕ) : N.mean (T n) = N.mean (T 0) := by
    unfold mean
    rw [N.variable_euler_heat h T ht n]
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have he : T (n + 1) = N.eulerKernel (h n) *ᵥ T n := by
      funext i
      rw [ht, N.eulerKernel_mulVec]
    have hs := N.deviation_euler_gap_le_exp (h n) eta g (hh n) hη (hm n) hg (T n)
    rw [hmean n, ← he] at hs
    calc
      _ ≤ Real.exp (-(2 * eta * g * h n)) * N.deviation (N.mean (T 0)) (T n) := hs
      _ ≤ Real.exp (-(2 * eta * g * h n)) *
          (Real.exp (-(2 * eta * g * ∑ k ∈ range n, h k)) *
            N.deviation (N.mean (T 0)) (T 0)) :=
        mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = _ := by
        rw [← mul_assoc, ← Real.exp_add, sum_range_succ]
        congr 2
        ring

/-- On a connected network, unbounded cumulative time yields actual variable-step
pointwise convergence to the initial capacity-weighted mean. -/
lemma variable_euler_tendsto_mean (h : ℕ → ℝ) (hh : ∀ n, 0 ≤ h n)
    (eta : ℝ) (hη : 0 < eta) (hm : ∀ n i, h n * N.exitRate i ≤ 1 - eta)
    (hconn : N.Connected) (hdiv : Tendsto (fun n : ℕ => ∑ k ∈ range n, h k) atTop atTop)
    (T : ℕ → ι → ℝ)
    (ht : ∀ n i, T (n + 1) i = T n i + h n * (N.inflow (T n) i / N.capacity i))
    (i : ι) : Tendsto (fun n => T n i) atTop (𝓝 (N.mean (T 0))) := by
  obtain ⟨g, hg0, hg⟩ := N.exists_pos_hasGap hconn
  have hc : 0 < 2 * eta * g := by positivity
  have hexp : Tendsto (fun n : ℕ => Real.exp (-(2 * eta * g * ∑ k ∈ range n, h k)))
      atTop (𝓝 0) := by
    simpa only [neg_mul, Function.comp_def] using
      Real.tendsto_exp_atBot.comp (hdiv.const_mul_atTop_of_neg (neg_neg_iff_pos.mpr hc))
  have hlim : Tendsto (fun n : ℕ => Real.exp (-(2 * eta * g * ∑ k ∈ range n, h k)) *
      N.deviation (N.mean (T 0)) (T 0)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hexp.mul_const (N.deviation (N.mean (T 0)) (T 0))
  apply Metric.tendsto_atTop.2
  intro ε hε
  have hp : 0 < N.capacity i / 2 * ε ^ 2 :=
    mul_pos (div_pos (N.capacity_pos i) (by norm_num)) (sq_pos_of_pos hε)
  obtain ⟨m, hm'⟩ := Metric.tendsto_atTop.1 hlim _ hp
  refine ⟨m, fun n hn => ?_⟩
  have hsmall := hm' n hn
  rw [Real.dist_0_eq_abs] at hsmall
  have hsmall' := (le_abs_self _).trans_lt hsmall
  have hD := (N.variable_euler_deviation_le_exp h hh eta g hη hm hg T ht n).trans_lt hsmall'
  have hpoint : N.capacity i / 2 * (T n i - N.mean (T 0)) ^ 2 ≤
      N.deviation (N.mean (T 0)) (T n) := by
    unfold deviation
    exact single_le_sum (fun j _ => mul_nonneg (div_nonneg (N.capacity_pos j).le (by norm_num))
      (sq_nonneg (T n j - N.mean (T 0)))) (mem_univ i)
  have hsq : (T n i - N.mean (T 0)) ^ 2 < ε ^ 2 :=
    (mul_lt_mul_iff_right₀ (div_pos (N.capacity_pos i) (by norm_num : (0 : ℝ) < 2))).mp
      (hpoint.trans_lt hD)
  rw [Real.dist_eq]
  exact (sq_lt_sq₀ (abs_nonneg _) hε.le).mp (by simpa only [sq_abs] using hsq)

end

/-! ## C. Finite-total-time control -/

namespace Examples

noncomputable section

/-- Positive increments with finite cumulative time. -/
def finiteTimeStep (n : ℕ) : ℝ := (1 / 8) * (1 / 2) ^ n

lemma finiteTimeStep_pos (n : ℕ) : 0 < finiteTimeStep n := by
  unfold finiteTimeStep
  positivity

lemma finiteTimeStep_le (n : ℕ) : finiteTimeStep n ≤ 1 / 8 := by
  unfold finiteTimeStep
  have hp : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith only [hp]

lemma finiteTimeStep_sum (n : ℕ) :
    (∑ k ∈ range n, finiteTimeStep k) = (1 / 4) * (1 - (1 / 2) ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, ih, finiteTimeStep, pow_succ]
    ring

/-- The cumulative increments have the finite limit one quarter. -/
lemma finiteTimeStep_tendsto :
    Tendsto (fun n : ℕ => ∑ k ∈ range n, finiteTimeStep k) atTop (𝓝 (1 / 4)) := by
  simp_rw [finiteTimeStep_sum]
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)
  convert (tendsto_const_nhds (x := (1 / 4 : ℝ))).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub h) using 1
  norm_num

/-- The amplitude of the exact two-body Euler recurrence. -/
def finiteTimeAmplitude : ℕ → ℝ
  | 0 => 1
  | n + 1 => (1 - 2 * finiteTimeStep n) * finiteTimeAmplitude n

lemma finiteTimeAmplitude_lower (n : ℕ) :
    1 - 2 * (∑ k ∈ range n, finiteTimeStep k) ≤ finiteTimeAmplitude n := by
  induction n with
  | zero => simp [finiteTimeAmplitude]
  | succ n ih =>
    rw [sum_range_succ, finiteTimeAmplitude]
    have h0 : 0 ≤ 1 - 2 * finiteTimeStep n := by linarith [finiteTimeStep_le n]
    have hs : 0 ≤ ∑ k ∈ range n, finiteTimeStep k :=
      sum_nonneg (fun k _ => (finiteTimeStep_pos k).le)
    calc
      _ ≤ (1 - 2 * finiteTimeStep n) * (1 - 2 * ∑ k ∈ range n, finiteTimeStep k) := by
        nlinarith [mul_nonneg (finiteTimeStep_pos n).le hs]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih h0

lemma finiteTimeAmplitude_ge_half (n : ℕ) : 1 / 2 ≤ finiteTimeAmplitude n := by
  have hs : (∑ k ∈ range n, finiteTimeStep k) ≤ 1 / 4 := by
    rw [finiteTimeStep_sum]
    nlinarith [pow_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)) n]
  linarith [finiteTimeAmplitude_lower n]

/-- An actual two-body trajectory with finite cumulative increments. -/
def finiteTimeTrajectory (n : ℕ) (i : Bool) : ℝ :=
  if i then 2 + finiteTimeAmplitude n else 2 - finiteTimeAmplitude n

lemma finiteTimeTrajectory_update (n : ℕ) (i : Bool) :
    finiteTimeTrajectory (n + 1) i = finiteTimeTrajectory n i +
      finiteTimeStep n * (coupled.inflow (finiteTimeTrajectory n) i / coupled.capacity i) := by
  cases i <;> norm_num [finiteTimeTrajectory, finiteTimeAmplitude, inflow, coupled,
    Fintype.sum_bool] <;> ring

/-- The connected pair has a uniform positive diagonal margin along these increments. -/
lemma finiteTimeStep_margin (n : ℕ) (i : Bool) :
    finiteTimeStep n * coupled.exitRate i ≤ 1 - (1 / 2 : ℝ) := by
  cases i <;> norm_num [exitRate, eulerRate, coupled, Fintype.sum_bool] <;>
    linarith [finiteTimeStep_le n]

/-- Even on the connected native pair, the finite-total-time recurrence stays
a fixed positive distance from the initial mean. -/
lemma finiteTime_no_consensus :
    ¬ Tendsto (fun n => finiteTimeTrajectory n true) atTop
      (𝓝 (coupled.mean (finiteTimeTrajectory 0))) := by
  have hm : coupled.mean (finiteTimeTrajectory 0) = 2 := by
    norm_num [mean, heat, coupled, finiteTimeTrajectory, finiteTimeAmplitude, Fintype.sum_bool]
  intro ht
  obtain ⟨m, hh⟩ := Metric.tendsto_atTop.1 ht (1 / 4) (by norm_num)
  have he := hh m le_rfl
  rw [hm, Real.dist_eq] at he
  have ha := finiteTimeAmplitude_ge_half m
  simp only [finiteTimeTrajectory, ite_true] at he
  have hb := (le_abs_self (2 + finiteTimeAmplitude m - 2)).trans_lt he
  linarith

/-- Positive increments and a uniform diagonal margin do not alone guarantee consensus.
The actual connected two-body recurrence is a finite-total-time counterexample. -/
lemma finiteTime_counterexample :
    coupled.Connected ∧ (∀ n, 0 < finiteTimeStep n) ∧
      Tendsto (fun n : ℕ => ∑ k ∈ range n, finiteTimeStep k) atTop (𝓝 (1 / 4)) ∧
      (∀ n i, finiteTimeStep n * coupled.exitRate i ≤ 1 - (1 / 2 : ℝ)) ∧
      (∀ n i, finiteTimeTrajectory (n + 1) i = finiteTimeTrajectory n i +
        finiteTimeStep n * (coupled.inflow (finiteTimeTrajectory n) i / coupled.capacity i)) ∧
      ¬ Tendsto (fun n => finiteTimeTrajectory n true) atTop
        (𝓝 (coupled.mean (finiteTimeTrajectory 0))) :=
  ⟨coupled_connected, finiteTimeStep_pos, finiteTimeStep_tendsto, finiteTimeStep_margin,
    finiteTimeTrajectory_update, finiteTime_no_consensus⟩

end

end Examples

end Thermodynamics.HeatNetwork
