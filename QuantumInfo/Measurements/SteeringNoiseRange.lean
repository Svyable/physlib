/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringPattern
public import QuantumInfo.Measurements.SteeringPrecision

/-!
# Noise ranges for the oblique three-setting example

Seven labels persist through a quarter percent noise and at least six persist through one percent.

## i. Overview

Use both cross correlations from the long probe axes to bound the number of
distinct response patterns in any model. Combine the resulting exclusion with
a rational tetrahedron and with the global mesh enclosure. Finally start from
the strictly interior point and compute bounds on the additional noise needed.

## ii. Key results

- `Steering.quarter_seven` and `Steering.quarter_interior` certify the new interior point.
- `Steering.oblique_interval` bounds the four-label transition at the original input.
- `Steering.additional_interval` bounds it after preliminary attenuation.

## iii. Table of contents

- A. Physical correlations
- B. Positive noise
- C. Transition intervals

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

variable {I : Type} [Fintype I] {v : ℝ}

/-! ## A. Physical correlations -/

lemma noise_count (P : Triad) (extra : Bool) (hv : 99/100 ≤ v)
    (h7 : extra = true → 399/400 ≤ v)
    (h : HiddenTriple I (noisy (v • testA P) 1) (noisy (v • testB P) 1)
      (noisy (v • testC P) 1)) : (if extra then 7 else 6) ≤ Fintype.card I := by
  obtain ⟨e, r, s, t, hr, hs, ht⟩ := h
  have ha := axis_corr P (2/3) (2/3 * -(1/4)) (1/3 * -(1/4))
  have hb := axis_corr P (2/3 * -(1/4)) (2/3) (1/3 * -(1/4))
  have hc := axis_corr P (2/3 * -(1/4)) (2/3 * -(1/4)) (1/3)
  refine budget_count extra (p := fun i => (e.distr i : ℝ)) (r := fun i => bias (r i))
    (s := fun i => bias (s i)) (t := fun i => bias (t i))
    (x := fun i => 3/2 * (e.states i).exp_val P.z)
    (y := fun i => 3/2 * (e.states i).exp_val P.x)
    (z := fun i => 3 * (e.states i).exp_val P.y) hv h7 (fun i => (e.distr i).2.1)
    e.distr.normalized ?_ ?_ ?_ (fun _ => ⟨bias_sq _, bias_sq _, bias_sq _⟩) ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact report_mean _ (by simp [testA, HermitianMat.trace_smul, axis_trace]) e r hr
  · exact report_mean _ (by simp [testB, HermitianMat.trace_smul, axis_trace]) e s hs
  · exact report_mean _ (by simp [testC, HermitianMat.trace_smul, axis_trace]) e t ht
  · intro i
    linarith [triad_direction P (e.states i) ((e.states i).exp_val P.z)
      ((e.states i).exp_val P.x) ((e.states i).exp_val P.y)]
  · rw [normalized_pair e r P.z _ (3/2) hr, testA, ha.1]; ring
  · rw [normalized_pair e s P.x _ (3/2) hs, testB, hb.2.1]; ring
  · rw [normalized_pair e t P.y _ 3 ht, testC, hc.2.2]; ring
  · rw [normalized_pair e s P.z _ (3/2) hs, testB, hb.1]; ring
  · rw [normalized_pair e t P.z _ (3/2) ht, testC, hc.1]; ring
  · rw [normalized_pair e r P.x _ (3/2) hr, testA, ha.2.1]; ring
  · rw [normalized_pair e t P.x _ (3/2) ht, testC, hc.2.1]; ring

/-! ## B. Positive noise -/

lemma quarter_seven (P : Triad) (hv : v ∈ Set.Icc (399/400 : ℝ) 1) :
    IsLeast (labelSizes (v • testA P) (v • testB P) (v • testC P)) 7 := by
  have ht : v ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hv.1], hv.2⟩
  have h := test_seven P
  have hu : 1 ≤ criticalVisibility 7 (testA P) (testB P) (testC P) := by
    apply (label_visibility_iff (by decide : 0 < 7) (Set.right_mem_Icc.mpr zero_le_one)).mp
    simpa only [one_smul] using fitsLabels_iff.mpr h.1
  refine ⟨fitsLabels_iff.mp ((label_visibility_iff (by decide : 0 < 7) ht).mpr
    (ht.2.trans hu)), ?_⟩
  rintro n ⟨J, inst, rfl, model⟩
  exact noise_count (v := v) P true (by linarith [hv.1]) (fun _ => hv.1) model

lemma quarter_interior (P : Triad) :
    attenuated (A := testA P) (B := testB P) (C := testC P) (axis_trace _ _ _ _)
      (axis_trace _ _ _ _) (axis_trace _ _ _ _) (399/400) ∈ interior sevenRegion := by
  have ht : (399/400 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  exact seven_interior _ _ _ (test_seven P) ht ((seven_window (test_seven P)
    ⟨ht.1.le, ht.2.le⟩).mp (quarter_seven P ⟨le_rfl, ht.2.le⟩))

lemma one_percent_six (P : Triad) (hv : 99/100 ≤ v) {n : ℕ}
    (h : n ∈ labelSizes (v • testA P) (v • testB P) (v • testC P)) : 6 ≤ n := by
  obtain ⟨J, inst, rfl, model⟩ := h
  exact noise_count P false hv (by simp) model

/-! ## C. Transition intervals -/

lemma oblique_interval (P : Triad) :
    collapseNoise (testA P) (testB P) (testC P) ∈ Set.Ioc (1/100 : ℝ) (1373/12500) := by
  constructor
  · by_contra! h
    have hf := (collapse_iff (by constructor <;> norm_num :
      (1/100 : ℝ) ∈ Set.Icc 0 1)).mpr h
    have he := one_percent_six P (by norm_num : (99/100 : ℝ) ≤ 1 - 1/100)
      (fitsLabels_iff.mp hf)
    exact (by decide : ¬ (6 : ℕ) ≤ 4) he
  · apply (collapse_iff (by constructor <;> norm_num : (1373/12500 : ℝ) ∈ Set.Icc 0 1)).mp
    rw [show 1 - (1373/12500 : ℝ) = 11127/12500 by norm_num]
    exact refined_fit P

lemma additional_interval (P : Triad) :
    let t := (399/400 : ℝ)
    collapseNoise (t • testA P) (t • testB P) (t • testC P) ∈
      Set.Ioc (1/133 : ℝ) (1789/16625) := by
  dsimp only
  rw [collapse_rescale _ _ _ (by constructor <;> norm_num : (399/400 : ℝ) ∈ Set.Ioc 0 1)]
  obtain ⟨hl, hu⟩ := oblique_interval P
  refine ⟨lt_max_of_lt_right ?_, max_le (by norm_num) ?_⟩
  · rw [lt_div_iff₀ (by norm_num)]
    linarith
  · rw [div_le_iff₀ (by norm_num)]
    linarith

end Steering
