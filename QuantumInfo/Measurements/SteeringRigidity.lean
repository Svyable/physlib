/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringCorners

/-!
# Rigidity on a steering boundary

Equality in a three-axis witness forces deterministic reports on every active label.

## i. Overview

Write the witness directions in an orthogonal qubit frame. They need not coincide
with the actual measurement directions. Equality forces each hidden Bloch vector
to match the three signed witness coefficients. Nonzero coefficients force all three
biases to have modulus one. The off-diagonal data then determine the pair moments.

## ii. Key results

- `Steering.saturated_signs` rules out genuine randomization at equality.
- `Steering.face_moments` extracts the sign moments of any realization.

## iii. Table of contents

- A. Equality in the witness
- B. Reading moments
- C. Oblique settings

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

variable {a b c u v w : ℝ} {I : Type} [Fintype I]

/-! ## A. Equality in the witness -/

/-- A direction with no zero components on the unit sphere. -/
structure FullDirection (a b c : ℝ) : Prop where
  unit : a ^ 2 + b ^ 2 + c ^ 2 = 1
  first : a ≠ 0
  second : b ≠ 0
  third : c ≠ 0

lemma unit_bias {x y : ℝ} (hx : x ≠ 0) (he : (x * y) ^ 2 = x ^ 2) : y ^ 2 = 1 := by
  rw [mul_pow] at he
  exact mul_left_cancel₀ (pow_ne_zero 2 hx) (he.trans (mul_one _).symm)

lemma sharp_dot (h : FullDirection a b c) {x y z r s t : ℝ}
    (hr : r ^ 2 ≤ 1) (hs : s ^ 2 ≤ 1) (ht : t ^ 2 ≤ 1)
    (hb : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1)
    (he : a * (r * x) + b * (s * y) + c * (t * z) = 1) :
    (r ^ 2 = 1 ∧ s ^ 2 = 1 ∧ t ^ 2 = 1) ∧ x = a * r ∧ y = b * s ∧ z = c * t := by
  have hu := h.unit
  have h1 : (a * r) ^ 2 ≤ a ^ 2 := by rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) hr
  have h2 : (b * s) ^ 2 ≤ b ^ 2 := by rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) hs
  have h3 : (c * t) ^ 2 ≤ c ^ 2 := by rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) ht
  have dx := sq_nonneg (x - a * r)
  have dy := sq_nonneg (y - b * s)
  have dz := sq_nonneg (z - c * t)
  refine ⟨⟨unit_bias h.first (by linarith), unit_bias h.second (by linarith),
    unit_bias h.third (by linarith)⟩, ?_, ?_, ?_⟩ <;>
    apply sub_eq_zero.mp <;> apply sq_eq_zero_iff.mp <;> linarith

lemma saturated_signs (P : Triad) (h : FullDirection a b c) (e : MEnsemble Qubit I)
    (r s t : I → ProbDistribution Bool)
    (hr : corr P.z (response e r) = a) (hs : corr P.x (response e s) = b)
    (ht : corr P.y (response e t) = c) (i : I) (hi : 0 < (e.distr i : ℝ)) :
    (bias (r i) ^ 2 = 1 ∧ bias (s i) ^ 2 = 1 ∧ bias (t i) ^ 2 = 1) ∧
      (e.states i).exp_val P.z = a * bias (r i) ∧
      (e.states i).exp_val P.x = b * bias (s i) ∧
      (e.states i).exp_val P.y = c * bias (t i) := by
  let score (j : I) := a * (bias (r j) * (e.states j).exp_val P.z) +
    b * (bias (s j) * (e.states j).exp_val P.x) +
    c * (bias (t j) * (e.states j).exp_val P.y)
  have hu := h.unit
  have hle (j : I) : score j ≤ 1 := by
    unfold score
    linarith [randomized_triad P (e.states j) (r j) (s j) (t j) a b c]
  have he : ∑ j, (e.distr j : ℝ) * score j = 1 := by
    calc
      _ = a * corr P.z (response e r) + b * corr P.x (response e s) +
          c * corr P.y (response e t) := by
        simp only [corr_response, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by unfold score; ring
      _ = _ := by rw [hr, hs, ht]; linarith
  have hz : ∑ j, (e.distr j : ℝ) * (1 - score j) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, he, ProbDistribution.normalized, sub_self]
  have hi' := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    mul_nonneg (e.distr j).2.1 (sub_nonneg.mpr (hle j)))).mp hz i (Finset.mem_univ i)
  have hv : score i = 1 := (sub_eq_zero.mp ((mul_eq_zero.mp hi').resolve_left hi.ne')).symm
  apply sharp_dot h (bias_sq _) (bias_sq _) (bias_sq _) _ hv
  linarith [triad_direction P (e.states i) ((e.states i).exp_val P.z)
    ((e.states i).exp_val P.x) ((e.states i).exp_val P.y)]

/-! ## B. Reading moments -/

lemma report_mean (A : HermitianMat Qubit ℂ) (ha : A.trace = 0) (e : MEnsemble Qubit I)
    (r : I → ProbDistribution Bool) (hr : response e r = noisy A 1) :
    ∑ i, (e.distr i : ℝ) * bias (r i) = 0 := by
  have he := congrArg HermitianMat.trace (congrFun hr true)
  have hf := congrArg HermitianMat.trace (congrFun hr false)
  simp only [response, HermitianMat.trace_sum, HermitianMat.trace_smul, MState.tr, mul_one, mass,
    noisy, HermitianMat.trace_add, ha, mul_zero, add_zero] at he hf
  simp only [bias, mul_sub, Finset.sum_sub_distrib, he, hf, sub_self]

lemma paired_report (T : HermitianMat Qubit ℂ) (e : MEnsemble Qubit I)
    (r s : I → ProbDistribution Bool) (hb : b ≠ 0) (hr : corr T (response e r) = b * u)
    (hs : ∀ i, 0 < (e.distr i : ℝ) → (e.states i).exp_val T = b * bias (s i)) :
    ∑ i, (e.distr i : ℝ) * (bias (r i) * bias (s i)) = u := by
  apply mul_left_cancel₀ hb
  rw [← hr, corr_response, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (e.distr i).2.1.eq_or_lt with h | h
  · simp [← h]
  · rw [hs i h]; ring

lemma probe_axis {T : HermitianMat Qubit ℂ} (h : T.mat * T.mat = 1) : probe T T = 2 := by
  change Inner.inner ℝ T T = 2
  rw [HermitianMat.inner_eq_re_trace, h]
  simp [Qubit]

lemma probe_cross {T U : HermitianMat Qubit ℂ} (h : T.mat * U.mat = -(U.mat * T.mat)) :
    probe U T = 0 ∧ probe T U = 0 := by
  have he : Inner.inner ℝ T U = -Inner.inner ℝ U T := by
    rw [HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace, h,
      Matrix.trace_neg, map_neg]
  rw [HermitianMat.inner_comm T U] at he
  change Inner.inner ℝ T U = 0 ∧ Inner.inner ℝ U T = 0
  rw [HermitianMat.inner_comm T U]
  constructor <;> linarith

/-! ## C. Oblique settings -/

/-- Observable with the given Bloch coordinates in the witness frame. -/
def axisVector (P : Triad) (x y z : ℝ) : HermitianMat Qubit ℂ :=
  x • P.z + y • P.x + z • P.y

lemma axis_trace (P : Triad) (x y z : ℝ) : (axisVector P x y z).trace = 0 := by
  simp [axisVector, HermitianMat.trace_add, HermitianMat.trace_smul, P.tz, P.tx, P.ty]

lemma axis_corr (P : Triad) (x y z : ℝ) :
    corr P.z (noisy (axisVector P x y z) 1) = x ∧
    corr P.x (noisy (axisVector P x y z) 1) = y ∧
    corr P.y (noisy (axisVector P x y z) 1) = z := by
  obtain ⟨hzx, hxz⟩ := probe_cross P.zx
  obtain ⟨hzy, hyz⟩ := probe_cross P.zy
  obtain ⟨hxy, hyx⟩ := probe_cross P.xy
  simp only [corr, noisy, signedCoord, Bool.false_eq_true, ↓reduceIte, map_smul,
    map_add, smul_eq_mul, axisVector, probe_axis P.zz, probe_axis P.xx, probe_axis P.yy,
    hzx, hxz, hzy, hyz, hxy, hyx]
  exact ⟨by ring, by ring, by ring⟩

lemma face_moments (P : Triad) (h : FullDirection a b c) (e : MEnsemble Qubit I)
    (r s t : I → ProbDistribution Bool)
    (hr : response e r = noisy (axisVector P a (b * u) (c * v)) 1)
    (hs : response e s = noisy (axisVector P (a * u) b (c * w)) 1)
    (ht : response e t = noisy (axisVector P (a * v) (b * w) c) 1) :
    SignMoments (fun i => (e.distr i : ℝ)) (fun i => bias (r i))
      (fun i => bias (s i)) (fun i => bias (t i)) u v w := by
  have h1 := axis_corr P a (b * u) (c * v)
  have h2 := axis_corr P (a * u) b (c * w)
  have h3 := axis_corr P (a * v) (b * w) c
  rw [← hr] at h1
  rw [← hs] at h2
  rw [← ht] at h3
  have he := saturated_signs P h e r s t h1.1 h2.2.1 h3.2.2
  exact ⟨fun i => (e.distr i).2.1, e.distr.normalized, fun i hi => (he i hi).1,
    report_mean _ (axis_trace _ _ _ _) e r hr, report_mean _ (axis_trace _ _ _ _) e s hs,
    report_mean _ (axis_trace _ _ _ _) e t ht,
    paired_report P.x e r s h.second h1.2.1 (fun i hi => (he i hi).2.2.1),
    paired_report P.y e r t h.third h1.2.2 (fun i hi => (he i hi).2.2.2),
    paired_report P.y e s t h.third h2.2.2 (fun i hi => (he i hi).2.2.2)⟩

end Steering
