/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringResidual

/-!
# Completeness of scalar steering certificates

Every feasible ensemble gives a balanced list in the same frame with zero residual.

## i. Overview

Project each hidden state onto the triad. The unconditional state centers
each of the three resulting lists. Correlations recover the signed sums.

## ii. Key results

- `Steering.project_balanced` verifies positivity and centering.
- `Steering.trial_iff` gives the exact scalar test at any label budget.

## iii. Table of contents

- A. Projections
- B. Completeness

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

variable {k : ℕ} {v : ℝ}

/-! ## A. Projections -/

/-- Subnormalized expectation values of an ensemble in an orthogonal frame. -/
def projectList (P : Triad) (e : MEnsemble Qubit (Fin k)) : BlochList k where
  p i := e.distr i
  x i := (e.distr i : ℝ) * (e.states i).exp_val P.z
  y i := (e.distr i : ℝ) * (e.states i).exp_val P.x
  z i := (e.distr i : ℝ) * (e.states i).exp_val P.y

lemma project_balanced (P : Triad) (e : MEnsemble Qubit (Fin k))
    (he : ∑ i, generatorBlock e i = (MState.uniform : MState Qubit).M) :
    Balanced (projectList P e) := by
  have hz (T : HermitianMat Qubit ℂ) (ht : T.trace = 0) :
      ∑ i, (e.distr i : ℝ) * (e.states i).exp_val T = 0 := by
    have h1 : probe T 1 = 0 := by
      change Inner.inner ℝ (1 : HermitianMat Qubit ℂ) T = 0
      rw [HermitianMat.one_inner, ht]
    have h := congrArg (probe T) he
    simp only [map_sum, generatorBlock, map_smul, smul_eq_mul, CPTPMap.uniform_matrix,
      h1, mul_zero] at h
    exact h
  refine ⟨fun i => ⟨(e.distr i).2.1, ?_⟩, e.distr.normalized, hz _ P.tz, hz _ P.tx, hz _ P.ty⟩
  have h := triad_direction P (e.states i) ((e.states i).exp_val P.z)
    ((e.states i).exp_val P.x) ((e.states i).exp_val P.y)
  simp only [projectList]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (e.distr i : ℝ))]

lemma project_row (P : Triad) (e : MEnsemble Qubit (Fin k))
    (r : Fin k → ProbDistribution Bool) {a b c : ℝ}
    (h : response e r = noisy (v • axisVector P a b c) 1) :
    RowFit (projectList P e) (fun i => bias (r i)) 0 (v*a) (v*b) (v*c) := by
  have hm := report_mean _ (by simp [HermitianMat.trace_smul, axis_trace]) e r h
  have hh (T : HermitianMat Qubit ℂ) :
      momentSum (fun i => bias (r i)) (fun i => (e.distr i : ℝ) * (e.states i).exp_val T) =
        v * corr T (noisy (axisVector P a b c) 1) := by
    rw [← scale_corr, ← h, corr_response]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨ha, hb, hc⟩ := axis_corr P a b c
  refine ⟨fun i => abs_le_of_sq_le_sq (by simpa using bias_sq (r i)) zero_le_one, ?_, ?_, ?_, ?_⟩
  · have hs : momentSum (fun i => bias (r i)) (projectList P e).p = 0 := by
      rw [← hm]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hs, abs_zero]
  · simp only [projectList, hh, ha, sub_self, abs_zero, le_refl]
  · simp only [projectList, hh, hb, sub_self, abs_zero, le_refl]
  · simp only [projectList, hh, hc, sub_self, abs_zero, le_refl]

/-! ## B. Completeness -/

lemma trial_iff (P : Triad) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    FitsLabels (v • testA P) (v • testB P) (v • testC P) k ↔
      ∃ (L : BlochList k) (r s t : Fin k → ℝ), TrialFit L r s t v 0 := by
  constructor
  · intro h
    obtain ⟨e, r, s, t, hr, hs, ht⟩ := (cover_iff_hidden (I := Fin k) _ _ _).mp h
    have he : ∑ i, generatorBlock e i = (MState.uniform : MState Qubit).M := by
      rw [← response_total e r, hr, ← Fintype.sum_bool (noisy _ 1), noisy_total]
    exact ⟨projectList P e, _, _, _, project_balanced P e he, project_row P e r hr,
      project_row P e s hs, project_row P e t ht⟩
  · rintro ⟨L, r, s, t, h⟩
    simpa only [mul_zero, sub_zero] using repair_fit P h le_rfl hv.2 (by simpa using hv.1)

end Steering
