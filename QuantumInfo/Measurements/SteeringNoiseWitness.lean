/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringNoiseCertificate
import Mathlib.Tactic.Module

/-!
# Four randomized labels below eleven percent noise

An asymmetric response tetrahedron retains 89.016 percent visibility for the rational triple.

## i. Overview

The inverse matrix recovers the four hidden operators. Computing squared Bloch
lengths avoids approximating square roots. Each positivity check then reduces
to an inequality of rationals. This gives a feasible point of the optimization
in `Steering.tetrahedron_maximum` without assuming that it is an optimizer.

## ii. Key results

- `Steering.rational_fit` verifies the four-label model.
- `Steering.tight_certificate` narrows the interval for the exact noise threshold.
- `Steering.interior_certificate_threshold` applies the bound to the strictly noisy input.

## iii. Table of contents

- A. Response tetrahedron
- B. Squared lengths
- C. Rational bounds

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

/-! ## A. Response tetrahedron -/

/-- Four response vectors in the cube, three of them using randomized responses. -/
def rationalResponses : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, 1, 1;
     1, 1, -1, -1;
     1, -1, 1, -697/2087;
     656/2087, -1329/4174, -1, 1]

/-- Barycentric coordinates of the response tetrahedron. -/
def rationalInverse : Matrix (Fin 4) (Fin 4) ℝ :=
  !![957522/5274637, 3365509/10549274, 4355569/10549274, 1452552/5274637;
     3359593/10549274, 954564/5274637, -4355569/10549274, -1452552/5274637;
     9613787/42197096, -4824633/21098548, 5511767/42197096, -4355569/10549274;
     11484761/42197096, -5724641/21098548, -5511767/42197096, 4355569/10549274]

lemma rational_simplex : CubeSimplex rationalResponses rationalInverse := by
  have h : rationalResponses * rationalInverse = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_four, rationalInverse, rationalResponses,
        Matrix.one_apply]
  refine ⟨?_, h, mul_eq_one_comm.mp h, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> intro i <;> fin_cases i <;> norm_num [rationalResponses]
  · intro i
    fin_cases i <;> norm_num [rationalInverse]

/-! ## B. Squared lengths -/

lemma axis_radial_sq (P : Triad) (x y z : ℝ) :
    radial (axisVector P x y z) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  have h := (radial_length (axis_trace P x y z)).pairing
  change Inner.inner ℝ (axisVector P x y z) (x • P.z + y • P.x + z • P.y) = _ at h
  rw [HermitianMat.inner_add_right, HermitianMat.inner_add_right,
    HermitianMat.inner_smul_right, HermitianMat.inner_smul_right,
    HermitianMat.inner_smul_right] at h
  change x * probe P.z (axisVector P x y z) + y * probe P.x (axisVector P x y z) +
    z * probe P.y (axisVector P x y z) = _ at h
  obtain ⟨hzx, hxz⟩ := probe_cross P.zx
  obtain ⟨hzy, hyz⟩ := probe_cross P.zy
  obtain ⟨hxy, hyx⟩ := probe_cross P.xy
  simp only [axisVector, map_smul, map_add, smul_eq_mul, probe_axis P.zz, probe_axis P.xx,
    probe_axis P.yy, hzx, hxz, hzy, hyz, hxy, hyx] at h
  unfold axisVector
  linarith

lemma row_square (P : Triad) (N : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 4) :
    radial (rowVector N (testA P) (testB P) (testC P) i) ^ 2 =
      ((8 * N i 1 - 2 * N i 2 - 2 * N i 3) / 12) ^ 2 +
      ((-2 * N i 1 + 8 * N i 2 - 2 * N i 3) / 12) ^ 2 +
      ((-N i 1 - N i 2 + 4 * N i 3) / 12) ^ 2 := by
  have he : rowVector N (testA P) (testB P) (testC P) i =
      axisVector P ((8 * N i 1 - 2 * N i 2 - 2 * N i 3) / 12)
        ((-2 * N i 1 + 8 * N i 2 - 2 * N i 3) / 12) ((-N i 1 - N i 2 + 4 * N i 3) / 12) := by
    unfold rowVector testA testB testC axisVector
    module
  rw [he, axis_radial_sq]

/-! ## C. Rational bounds -/

lemma refined_fit (P : Triad) :
    FitsLabels ((11127/12500 : ℝ) • testA P) ((11127/12500 : ℝ) • testB P)
      ((11127/12500 : ℝ) • testC P) 4 := by
  have ht : (11127/12500 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
  refine tetra_model (axis_trace _ _ _ _) (axis_trace _ _ _ _) (axis_trace _ _ _ _)
    ht rational_simplex ?_
  rw [tetraVisibility, Finset.le_inf'_iff]
  intro i _
  have hp := rational_simplex.2.2.2 i
  have hr : 0 ≤ radial (rowVector rationalInverse (testA P) (testB P) (testC P) i) := by
    unfold radial
    positivity
  rw [rowLimit_iff hp ht, ← sq_le_sq₀ (mul_nonneg ht.1 hr) hp,
    mul_pow, row_square]
  fin_cases i <;> norm_num [rationalInverse]

lemma rational_fit (P : Triad) :
    FitsLabels ((89/100 : ℝ) • testA P) ((89/100 : ℝ) • testB P) ((89/100 : ℝ) • testC P) 4 := by
  have h := (label_visibility_iff (by decide : 0 < 4)
    (by constructor <;> norm_num : (11127/12500 : ℝ) ∈ Set.Icc 0 1)).mp (refined_fit P)
  exact (label_visibility_iff (by decide : 0 < 4)
    (by constructor <;> norm_num : (89/100 : ℝ) ∈ Set.Icc 0 1)).mpr (by linarith)

lemma tight_certificate (P : Triad) :
    collapseNoise (testA P) (testB P) (testC P) ∈ Set.Ioc (1/10000 : ℝ) (11/100) := by
  refine ⟨(certificate_threshold P).1, (collapse_iff
    (by constructor <;> norm_num : (11/100 : ℝ) ∈ Set.Icc 0 1)).mp ?_⟩
  rw [show 1 - (11/100 : ℝ) = 89/100 by norm_num]
  exact rational_fit P

/-- Starting at the certified interior point, this bounds the *additional* noise.
The strict positivity follows from the impossibility of using six labels. -/
lemma interior_certificate_threshold (P : Triad) :
    let t := (9999/10000 : ℝ)
    collapseNoise (t • testA P) (t • testB P) (t • testC P) ∈ Set.Ioc (0 : ℝ) (1099/9999) := by
  dsimp only
  rw [collapse_rescale _ _ _ (by constructor <;> norm_num : (9999/10000 : ℝ) ∈ Set.Ioc 0 1)]
  obtain ⟨hl, hu⟩ := tight_certificate P
  refine ⟨lt_max_of_lt_right (div_pos (by linarith) (by norm_num)), max_le (by norm_num) ?_⟩
  rw [div_le_iff₀ (by norm_num)]
  linarith

end Steering
