/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringPerturbation
public import QuantumInfo.Measurements.SteeringRobustSigns

/-!
# A rational interior certificate for seven labels

At one part in ten thousand of white noise the explicit oblique triple still requires seven labels.

## i. Overview

Normalize the qubit expectations by the witness components. The total squared
defect is controlled by the lost visibility. This converts three observed cross
correlations into approximate moments of the response biases. The robust sign
count then rules out six labels without a compactness argument.

## ii. Key results

- `Steering.certificate_lower` gives a quantitative cardinality bound.
- `Steering.certificate_interior` places a rational point in the open seven-label region.
- `Steering.certificate_threshold` brackets the sharp four-label transition.

## iii. Table of contents

- A. Fixed observables and normalized correlations
- B. Transferring the moment estimates
- C. Noise and the open region

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

variable {I : Type} [Fintype I] {v : ℝ}

/-! ## A. Fixed observables and normalized correlations -/

/-- First setting at the perturbation of one quarter. -/
def testA (P : Triad) := axisVector P (2/3) (2/3 * -(1/4)) (1/3 * -(1/4))

/-- Second setting at the perturbation of one quarter. -/
def testB (P : Triad) := axisVector P (2/3 * -(1/4)) (2/3) (1/3 * -(1/4))

/-- Third setting at the perturbation of one quarter. -/
def testC (P : Triad) := axisVector P (2/3 * -(1/4)) (2/3 * -(1/4)) (1/3)

lemma test_seven (P : Triad) : IsLeast (labelSizes (testA P) (testB P) (testC P)) 7 :=
  seven_labels P (by constructor <;> norm_num : FullDirection (2/3) (2/3) (1/3))
    (by norm_num : (0 : ℝ) < 1/4) (by norm_num)

lemma scale_corr (T A : HermitianMat Qubit ℂ) (v : ℝ) :
    corr T (noisy (v • A) 1) = v * corr T (noisy A 1) := by
  simp only [corr, noisy, signedCoord, Bool.false_eq_true, ↓reduceIte, map_smul,
    map_add, smul_eq_mul]
  ring

lemma normalized_pair (e : MEnsemble Qubit I) (r : I → ProbDistribution Bool)
    (T A : HermitianMat Qubit ℂ) (k : ℝ) (he : response e r = noisy (v • A) 1) :
    pairMean (fun i => (e.distr i : ℝ)) (fun i => bias (r i))
      (fun i => k * (e.states i).exp_val T) = k * (v * corr T (noisy A 1)) := by
  rw [← scale_corr, ← he, corr_response, Finset.mul_sum, pairMean]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma loss_sum {p r s t x y z : I → ℝ} (hn : ∑ i, p i = 1)
    (hr : pairMean p r x = v) (hs : pairMean p s y = v) (ht : pairMean p t z = v) :
    ∑ i, p i * signLoss (r i) (s i) (t i) (x i) (y i) (z i) = 18 * (1 - v) := by
  calc
    _ = 18 * (∑ i, p i) - 8 * pairMean p r x - 8 * pairMean p s y - 2 * pairMean p t z := by
      simp only [pairMean, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by unfold signLoss; ring
    _ = _ := by rw [hn, hr, hs, ht]; ring

/-! ## B. Transferring the moment estimates -/

lemma sign_witness {p r s t x y z : I → ℝ} (hv : v ∈ Set.Icc (9999/10000 : ℝ) 1)
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (mr : ∑ i, p i * r i = 0) (ms : ∑ i, p i * s i = 0) (mt : ∑ i, p i * t i = 0)
    (hb : ∀ i, r i ^ 2 ≤ 1 ∧ s i ^ 2 ≤ 1 ∧ t i ^ 2 ≤ 1)
    (he : ∀ i, 4 * x i ^ 2 + 4 * y i ^ 2 + z i ^ 2 ≤ 9)
    (hr : pairMean p r x = v) (hs : pairMean p s y = v) (ht : pairMean p t z = v)
    (hry : pairMean p r y = -v / 4) (hrz : pairMean p r z = -v / 4)
    (hsz : pairMean p s z = -v / 4) : 7 ≤ Fintype.card I := by
  let L := fun i => signLoss (r i) (s i) (t i) (x i) (y i) (z i)
  have hl : ∑ i, p i * L i = 18 * (1 - v) := loss_sum hn hr hs ht
  have hd (i : I) := loss_bounds (hb i).1 (hb i).2.1 (hb i).2.2 (he i)
  refine robust_count (p := p) (r := r) (s := s) (t := t) (L := L)
    ⟨hp, hn, mr, ms, mt, hb, fun i => (hd i).1, ?_, ?_, ?_, ?_⟩
  · rw [hl]; linarith [hv.1]
  · exact close_pair hv hp hn hl (fun i => (hb i).1) (fun i => (hd i).2.1) hry
  · exact close_pair hv hp hn hl (fun i => (hb i).1) (fun i => (hd i).2.2) hrz
  · exact close_pair hv hp hn hl (fun i => (hb i).2.1) (fun i => (hd i).2.2) hsz

lemma certificate_lower (P : Triad) (hv : v ∈ Set.Icc (9999/10000 : ℝ) 1)
    (h : HiddenTriple I (noisy (v • testA P) 1) (noisy (v • testB P) 1)
      (noisy (v • testC P) 1)) : 7 ≤ Fintype.card I := by
  obtain ⟨e, r, s, t, hr, hs, ht⟩ := h
  have ha := axis_corr P (2/3) (2/3 * -(1/4)) (1/3 * -(1/4))
  have hb := axis_corr P (2/3 * -(1/4)) (2/3) (1/3 * -(1/4))
  have hc := axis_corr P (2/3 * -(1/4)) (2/3 * -(1/4)) (1/3)
  refine sign_witness (p := fun i => (e.distr i : ℝ)) (r := fun i => bias (r i))
    (s := fun i => bias (s i)) (t := fun i => bias (t i))
    (x := fun i => 3/2 * (e.states i).exp_val P.z)
    (y := fun i => 3/2 * (e.states i).exp_val P.x)
    (z := fun i => 3 * (e.states i).exp_val P.y) hv (fun i => (e.distr i).2.1)
    e.distr.normalized ?_ ?_ ?_ (fun _ => ⟨bias_sq _, bias_sq _, bias_sq _⟩) ?_
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact report_mean _ (by simp [testA, HermitianMat.trace_smul, axis_trace]) e r hr
  · exact report_mean _ (by simp [testB, HermitianMat.trace_smul, axis_trace]) e s hs
  · exact report_mean _ (by simp [testC, HermitianMat.trace_smul, axis_trace]) e t ht
  · intro i
    linarith [triad_direction P (e.states i) ((e.states i).exp_val P.z)
      ((e.states i).exp_val P.x) ((e.states i).exp_val P.y)]
  · rw [normalized_pair e r P.z _ (3/2) hr, testA, ha.1]; ring
  · rw [normalized_pair e s P.x _ (3/2) hs, testB, hb.2.1]; ring
  · rw [normalized_pair e t P.y _ 3 ht, testC, hc.2.2]; ring
  · rw [normalized_pair e r P.x _ (3/2) hr, testA, ha.2.1]; ring
  · rw [normalized_pair e r P.y _ 3 hr, testA, ha.2.2]; ring
  · rw [normalized_pair e s P.y _ 3 hs, testB, hb.2.2]; ring

/-! ## C. Noise and the open region -/

lemma certificate_seven (P : Triad) (hv : v ∈ Set.Icc (9999/10000 : ℝ) 1) :
    IsLeast (labelSizes (v • testA P) (v • testB P) (v • testC P)) 7 := by
  have ht : v ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hv.1], hv.2⟩
  have h := test_seven P
  have hu : 1 ≤ criticalVisibility 7 (testA P) (testB P) (testC P) := by
    apply (label_visibility_iff (by decide : 0 < 7) (Set.right_mem_Icc.mpr zero_le_one)).mp
    simpa only [one_smul] using fitsLabels_iff.mpr h.1
  refine ⟨fitsLabels_iff.mp ((label_visibility_iff (by decide : 0 < 7) ht).mpr
    (ht.2.trans hu)), ?_⟩
  rintro n ⟨J, inst, rfl, model⟩
  exact certificate_lower P hv model

lemma certificate_interior (P : Triad) :
    attenuated (A := testA P) (B := testB P) (C := testC P) (axis_trace _ _ _ _)
      (axis_trace _ _ _ _) (axis_trace _ _ _ _) (9999/10000) ∈ interior sevenRegion := by
  have ht : (9999/10000 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  exact seven_interior _ _ _ (test_seven P) ht ((seven_window (test_seven P)
    ⟨ht.1.le, ht.2.le⟩).mp (certificate_seven P ⟨le_rfl, ht.2.le⟩))

lemma certificate_threshold (P : Triad) :
    collapseNoise (testA P) (testB P) (testC P) ∈ Set.Ioc (1/10000 : ℝ) (1/3) := by
  have h := (seven_window (test_seven P)
    (by constructor <;> norm_num : (9999/10000 : ℝ) ∈ Set.Icc 0 1)).mp
    (certificate_seven P (by constructor <;> norm_num))
  have hm := visibility_mono (by decide : 0 < 4) (by decide : 4 ≤ 6) (testA P) (testB P) (testC P)
  refine ⟨by unfold collapseNoise; linarith, ?_⟩
  exact (perturbed_noise P (by constructor <;> norm_num : FullDirection (2/3) (2/3) (1/3))
    (by norm_num : (0 : ℝ) < 1/4) (by norm_num)).2.trans (by norm_num)

end Steering
