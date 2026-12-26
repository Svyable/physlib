/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringArithmetic
public import QuantumInfo.Measurements.SteeringProjection
public import QuantumInfo.Measurements.SteeringRational

/-!
# Exact steering thresholds from rational sequences

One formula specifies the three changes of minimum cardinality with a certified convergence rate.

## i. Overview

At resolution `n` maximize the accepted visibility over a finite rational grid.
Rounding an optimal model loses at most one mesh unit of visibility. Conversely,
repairing a passing code loses at most `260*k` units at budget `k`. This gives
both a rational approximation algorithm and a finite obstruction at every
strictly smaller noise fraction. The endpoint itself admits an exact model.

## ii. Key results

- `Steering.finite_interval` bounds the error independently of the maximizing code.
- `Steering.endpoint_eq` identifies the physical cut with the arithmetic real.
- `Steering.strict_obstruction` gives a complete family of finite exclusion tests.
- `Steering.optimal_endpoints` certifies matching models and minimality.

## iii. Table of contents

- A. Two directions of approximation
- B. Exact arithmetic cut
- C. Attaining the minimum

## iv. References

* None.

-/

@[expose] public section

namespace Steering

variable {k n : ℕ}

/-! ## A. Two directions of approximation -/

/-- Lower endpoint of the finite noise enclosure. -/
def lowerNoise (k n : ℕ) : ℚ := 1 - meshMaximum k n - 1 / (n : ℚ)

/-- Upper endpoint of the finite noise enclosure. -/
def upperNoise (k n : ℕ) : ℚ := 1 - meshMaximum k n + 260*k*(1 / (n : ℚ))

noncomputable section

lemma mesh_complete (P : Triad) (hk : 0 < k) (hn : 0 < n) :
    criticalVisibility k (testA P) (testB P) (testC P) ≤ (meshMaximum k n : ℝ) + 1 / n := by
  have hv := critical_bounds hk (testA P) (testB P) (testC P)
  obtain ⟨L, r, s, t, h⟩ := (trial_iff P hv).mp ((label_visibility_iff hk hv).mpr le_rfl)
  obtain ⟨u, hu, he⟩ := round_trial hk hn (by rw [abs_of_nonneg hv.1]; exact hv.2) h
  have hq : meshScore u ≤ meshMaximum k n :=
    Finset.le_sup' meshScore (Finset.mem_univ u)
  have hr : (meshScore u : ℝ) ≤ meshMaximum k n := by exact_mod_cast hq
  rw [score_pass u hu] at hr
  linarith only [hr, (abs_le.mp he).1]

lemma mesh_sound (P : Triad) (hk : 0 < k) (hn : 0 < n) :
    (meshMaximum k n : ℝ) - 260*k*(1 / (n : ℝ)) ≤
      criticalVisibility k (testA P) (testB P) (testC P) := by
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (meshScore (k := k) (n := n))
  rw [meshMaximum, hu]
  by_cases h : MeshPass u
  · rw [score_pass u h]
    have hv := (le_abs_self _).trans (node_bound hn u.2)
    unfold MeshPass at h
    linarith only [repair_bound P hk h (by positivity) hv]
  · rw [score_fail u h]
    exact (sub_nonpos.mpr (by linarith [show (0 : ℝ) ≤ 260*k*(1 / (n : ℝ)) by positivity])).trans
      (critical_bounds hk _ _ _).1

lemma finite_interval (P : Triad) (hk : 0 < k) (hn : 0 < n) :
    noiseCut P k ∈ Set.Icc (lowerNoise k n : ℝ) (upperNoise k n : ℝ) ∧
      upperNoise k n - lowerNoise k n = (260*k+1 : ℚ) / n := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold lowerNoise noiseCut
    push_cast
    linarith only [mesh_complete P hk hn]
  · unfold upperNoise noiseCut
    push_cast
    linarith only [mesh_sound P hk hn]
  · unfold upperNoise lowerNoise
    ring

/-! ## B. Exact arithmetic cut -/

/-- Exact real defined solely by the finite rational searches. -/
def arithmeticCut (k : ℕ) : ℝ := sSup {a : ℝ | ∃ n : ℕ, 0 < n ∧ a = lowerNoise k n}

lemma lower_witness (P : Triad) (hk : 0 < k) {η : ℝ} (h : η < noiseCut P k) :
    ∃ n : ℕ, 0 < n ∧ η < (lowerNoise k n : ℝ) := by
  have hd := sub_pos.mpr h
  obtain ⟨n, hn⟩ := exists_nat_gt ((260*k+1 : ℝ) / (noiseCut P k - η))
  have hn' : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hn'' : 0 < n := by exact_mod_cast hn'
  obtain ⟨hb, he⟩ := finite_interval P hk hn''
  have hr : (upperNoise k n : ℝ) - lowerNoise k n = (260*k+1 : ℝ) / n := by
    exact_mod_cast he
  have hw : (260*k+1 : ℝ) / n < noiseCut P k - η := by
    rw [div_lt_iff₀ hn', mul_comm]
    exact (div_lt_iff₀ hd).mp hn
  exact ⟨n, hn'', by linarith only [hb.2, hr, hw]⟩

lemma endpoint_eq (P : Triad) (hk : 0 < k) : arithmeticCut k = noiseCut P k := by
  have ha : IsLUB {a : ℝ | ∃ n : ℕ, 0 < n ∧ a = lowerNoise k n} (noiseCut P k) := by
    constructor
    · rintro _ ⟨n, hn, rfl⟩
      exact (finite_interval P hk hn).1.1
    · intro b hb
      by_contra! h
      obtain ⟨n, hn, he⟩ := lower_witness P hk h
      exact he.not_ge (hb ⟨n, hn, rfl⟩)
  exact ha.sSup_eq

/-- A failing budget always has a finite witness, even arbitrarily close to the cut. -/
lemma strict_obstruction (P : Triad) (hk : 0 < k) {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    ¬ FitsLabels ((1-η) • testA P) ((1-η) • testB P) ((1-η) • testC P) k ↔
      ∃ n : ℕ, 0 < n ∧ η < (lowerNoise k n : ℝ) := by
  have hv : 1-η ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hη.2, sub_le_self _ hη.1⟩
  rw [label_visibility_iff hk hv, not_le]
  constructor
  · intro h
    exact lower_witness P hk (by unfold noiseCut; linarith)
  · rintro ⟨n, hn, h⟩
    have ht := h.trans_le (finite_interval P hk hn).1.1
    unfold noiseCut at ht
    linarith

/-! ## C. Attaining the minimum -/

/-- An exact balanced model at the arithmetic cut, with all smaller budgets excluded. -/
def OptimalTrial (P : Triad) (k : ℕ) : Prop :=
  (∃ (L : BlochList k) (r s t : Fin k → ℝ), TrialFit L r s t (1 - arithmeticCut k) 0) ∧
    AtCount P (arithmeticCut k) k

lemma endpoint_model (P : Triad) (hk : 0 < k) (h : AtCount P (noiseCut P k) k) :
    OptimalTrial P k := by
  rw [OptimalTrial, endpoint_eq P hk]
  refine ⟨?_, h⟩
  have hv := critical_bounds hk (testA P) (testB P) (testC P)
  rw [noiseCut, sub_sub_cancel]
  exact (trial_iff P hv).mp ((label_visibility_iff hk hv).mpr le_rfl)

lemma optimal_endpoints (P : Triad) : OptimalTrial P 6 ∧ OptimalTrial P 5 ∧ OptimalTrial P 4 := by
  obtain ⟨h6, h5, h4⟩ := rational_windows P
  have b6 : noiseCut P 6 ∈ Set.Ico (0 : ℝ) 1 := by constructor <;> linarith [h6.1, h6.2]
  have b5 : noiseCut P 5 ∈ Set.Ico (0 : ℝ) 1 := by constructor <;> linarith [h5.1, h5.2]
  have b4 : noiseCut P 4 ∈ Set.Ico (0 : ℝ) 1 := by constructor <;> linarith [h4.1, h4.2]
  refine ⟨endpoint_model P (by decide) ((label_staircase P b6).2.1.mpr ⟨le_rfl, ?_⟩),
    endpoint_model P (by decide) ((label_staircase P b5).2.2.1.mpr ⟨le_rfl, ?_⟩),
    endpoint_model P (by decide) ((label_staircase P b4).2.2.2.mpr le_rfl)⟩
  · linarith [h6.2, h5.1]
  · linarith [h5.2, h4.1]

end

end Steering
