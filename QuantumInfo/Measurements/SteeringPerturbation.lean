/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringCollapse
import Mathlib.Tactic.Module

/-!
# Noise sensitivity of the seven-label family

The sharp collapse threshold is positive for each triple but has no positive uniform lower bound.

## i. Overview

Perturb all three pair moments by the same negative amount. This preserves linear
independence. A four-generator model for the original orthogonal triple still works
after a controlled loss of visibility. The resulting explicit upper bound on the
sharp noise fraction tends to zero with the perturbation.

## ii. Key results

- `Steering.perturbed_independent` verifies the spanning hypothesis for the whole family.
- `Steering.perturbed_noise` bounds the exact threshold on both sides.
- `Steering.arbitrarily_small_collapse` rules out a uniform positive threshold.
- `Steering.interior_small_collapse` gives the same conclusion for interior points.

## iii. Table of contents

- A. Independence
- B. Keeping the original generators
- C. Sensitivity

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

variable {a b c d : ℝ} {A B C : HermitianMat Qubit ℂ}

/-! ## A. Independence -/

lemma skew_kernel {x y z : ℝ} (hd : 0 < d) (hu : d < 1 / 3)
    (hx : x - d * (y + z) = 0) (hy : y - d * (x + z) = 0)
    (hz : z - d * (x + y) = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have hs := (mul_eq_zero.mp
    (show (1 - 2 * d) * (x + y + z) = 0 by linarith)).resolve_left (by linarith)
  have he := congrArg (fun r => d * r) hs
  change d * (x + y + z) = d * 0 at he
  have hp : 1 + d ≠ 0 := by linarith
  exact ⟨(mul_eq_zero.mp (show (1 + d) * x = 0 by linarith)).resolve_left hp,
    (mul_eq_zero.mp (show (1 + d) * y = 0 by linarith)).resolve_left hp,
    (mul_eq_zero.mp (show (1 + d) * z = 0 by linarith)).resolve_left hp⟩

lemma perturbed_independent (P : Triad) (h : FullDirection a b c) (hd : 0 < d)
    (hu : d < 1 / 3) :
    LinearIndependent ℝ ![(1 : HermitianMat Qubit ℂ), axisVector P a (b * -d) (c * -d),
      axisVector P (a * -d) b (c * -d), axisVector P (a * -d) (b * -d) c] := by
  rw [Fintype.linearIndependent_iff]
  intro f hf
  rw [Fin.sum_univ_four] at hf
  have ht := congrArg HermitianMat.trace hf
  simp [HermitianMat.trace_add, HermitianMat.trace_smul, axis_trace, Qubit] at ht
  have h0 : f 0 = 0 := by linarith
  simp [h0, axisVector] at hf
  have he : (a * (f 1 - d * (f 2 + f 3))) • P.z +
      (b * (f 2 - d * (f 1 + f 3))) • P.x + (c * (f 3 - d * (f 1 + f 2))) • P.y = 0 := by
    exact Eq.trans (by module) hf
  obtain ⟨hx, hy, hz⟩ := axes_zero P he
  obtain ⟨h1, h2, h3⟩ := skew_kernel hd hu ((mul_eq_zero.mp hx).resolve_left h.first)
    ((mul_eq_zero.mp hy).resolve_left h.second) ((mul_eq_zero.mp hz).resolve_left h.third)
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-! ## B. Keeping the original generators -/

lemma perturb_cover {G : Fin 4 → HermitianMat Qubit ℂ} (hg : G ∈ parentSet 4)
    (ha : Covered G (noisy A 1 true)) (hb : Covered G (noisy B 1 true))
    (hc : Covered G (noisy C 1 true)) (hd : 0 < d) :
    Covered G (noisy ((1 / (1 + 2 * d)) • (A - d • B - d • C)) 1 true) := by
  rw [support_iff hg]
  intro f
  have hA := (support_iff hg A 1).mp (by rw [one_smul]; exact ha) f
  have hB := (support_iff hg B 1).mp (by rw [one_smul]; exact hb) (-f)
  have hC := (support_iff hg C 1).mp (by rw [one_smul]; exact hc) (-f)
  have he : budget G (-f) = budget G f := by simp [budget]
  rw [he, one_mul] at hB hC
  change -f B ≤ budget G f at hB
  change -f C ≤ budget G f at hC
  rw [map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hB hd.le, mul_le_mul_of_nonneg_left hC hd.le]

lemma perturb_fit (h : FitsLabels A B C 4) (hd : 0 < d) :
    FitsLabels ((1 / (1 + 2 * d)) • (A - d • B - d • C))
      ((1 / (1 + 2 * d)) • (B - d • A - d • C))
      ((1 / (1 + 2 * d)) • (C - d • A - d • B)) 4 := by
  obtain ⟨G, hp, ht, ha, hb, hc⟩ := h
  have hg : G ∈ parentSet 4 := ⟨hp, ht⟩
  exact ⟨G, hp, ht, perturb_cover hg ha hb hc hd, perturb_cover hg hb ha hc hd,
    perturb_cover hg hc ha hb hd⟩

/-! ## C. Sensitivity -/

/-- The bound comes from a particular feasible parent. The optimized transition can be earlier. -/
lemma perturbed_noise (P : Triad) (h : FullDirection a b c) (hd : 0 < d) (hu : d < 1 / 3) :
    let A := axisVector P a (b * -d) (c * -d)
    let B := axisVector P (a * -d) b (c * -d)
    let C := axisVector P (a * -d) (b * -d) c
    0 < collapseNoise A B C ∧ collapseNoise A B C ≤ 2 * d / (1 + 2 * d) := by
  dsimp only
  have hl := seven_to_four (axis_trace _ _ _ _) (axis_trace _ _ _ _) (axis_trace _ _ _ _)
    (seven_labels P h hd hu)
  refine ⟨hl.1.trans_le hl.2.1, ?_⟩
  have hp : FitsLabels (a • P.z) (b • P.x) (c • P.y) 4 := by
    apply fitsLabels_iff.mpr
    refine ⟨Bool × Bool, inferInstance, by simp, ?_⟩
    rw [scaled_noisy, scaled_noisy, scaled_noisy]
    exact parity_model P h.unit.le
  have hf := perturb_fit hp hd
  have he : 1 - 2 * d / (1 + 2 * d) = 1 / (1 + 2 * d) := by
    field_simp
    ring
  have ht : 2 * d / (1 + 2 * d) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  apply (collapse_iff ht).mp
  rw [he]
  rw [show axisVector P a (b * -d) (c * -d) =
        a • P.z - d • b • P.x - d • c • P.y by unfold axisVector; module,
    show axisVector P (a * -d) b (c * -d) =
        b • P.x - d • a • P.z - d • c • P.y by unfold axisVector; module,
    show axisVector P (a * -d) (b * -d) c =
        c • P.y - d • a • P.z - d • b • P.x by unfold axisVector; module]
  exact hf

/-- There is no uniform positive white-noise floor before collapse from seven to four. -/
lemma arbitrarily_small_collapse {ε : ℝ} (hε : 0 < ε) :
    ∃ A B C : HermitianMat Qubit ℂ, A.trace = 0 ∧ B.trace = 0 ∧ C.trace = 0 ∧
      LinearIndependent ℝ ![(1 : HermitianMat Qubit ℂ), A, B, C] ∧
      IsLeast (labelSizes A B C) 7 ∧ collapseNoise A B C ∈ Set.Ioo 0 ε := by
  obtain ⟨d, hd, hh⟩ := exists_between (show 0 < min (1 / 3 : ℝ) (ε / 2) by positivity)
  obtain ⟨hu, he⟩ := lt_min_iff.mp hh
  have h : FullDirection (2/3) (2/3) (1/3) := by constructor <;> norm_num
  have hb := perturbed_noise pauliTriad h hd hu
  refine ⟨_, _, _, axis_trace _ _ _ _, axis_trace _ _ _ _, axis_trace _ _ _ _,
    perturbed_independent pauliTriad h hd hu, seven_labels pauliTriad h hd hu,
    hb.1, hb.2.trans_lt ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  linarith [mul_pos hd hε]

/-- Even restricting the initial geometry to the open seven-label region gives no
positive uniform lower bound on the amount of noise required for four labels. -/
lemma interior_small_collapse {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ interior sevenRegion,
      LinearIndependent ℝ ![(1 : HermitianMat Qubit ℂ), p.val.1, p.val.2.1, p.val.2.2] ∧
      collapseNoise p.val.1 p.val.2.1 p.val.2.2 ∈ Set.Ioo 0 ε := by
  obtain ⟨A, B, C, ha, hb, hc, hi, h, he⟩ := arbitrarily_small_collapse hε
  obtain ⟨t, ht, _, hm⟩ := small_noise_seven h hε
  have hw := (seven_window h ⟨ht.1.le, ht.2.le⟩).mp hm
  refine ⟨attenuated ha hb hc t, seven_interior ha hb hc h ht hw, target_independent hi ht.1, ?_⟩
  change collapseNoise (t • A) (t • B) (t • C) ∈ Set.Ioo 0 ε
  rw [collapse_rescale A B C ⟨ht.1, ht.2.le⟩]
  have hv := critical_bounds (by decide : 0 < 4) A B C
  have hl := visibility_mono (by decide : 0 < 4) (by decide : 4 ≤ 6) A B C
  refine ⟨lt_max_of_lt_right (div_pos ?_ ht.1), max_lt hε (lt_of_le_of_lt ?_ he.2)⟩
  · unfold collapseNoise
    linarith
  · rw [div_le_iff₀ ht.1]
    unfold collapseNoise
    linarith [mul_le_of_le_one_right hv.1 ht.2.le]

end Steering
