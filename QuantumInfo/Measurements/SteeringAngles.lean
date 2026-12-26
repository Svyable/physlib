/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringLengths
import Mathlib.Tactic.Module

/-!
# Visibility thresholds at arbitrary measurement angles

The exact compatibility boundary of two qubit settings depends on their angle and both visibilities.

## i. Overview

The anticommutator of the two observables specifies the cosine of their relative angle.
The two operator lengths then obey the parallelogram law. Eliminating square roots on
the physical visibility interval gives a polynomial criterion. For equal visibility
the threshold is the reciprocal square root of one plus the absolute sine of the angle.

## ii. Key results

- `Steering.tilted_angle` realizes every angle in any orthogonal qubit frame.
- `Steering.angle_iff` characterizes two independently attenuated settings.
- `Steering.angle_threshold` specializes the criterion to equal visibility.
- `Steering.angle_experiment` realizes both settings on the same entangled pair.

## iii. Table of contents

- A. Angle and lengths
- B. Eliminating the square roots
- C. Equal visibility
- D. Physical realization

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

variable {T U : HermitianMat Qubit ℂ} {θ a b : ℝ}

/-! ## A. Angle and lengths -/

/-- The qubit observables square to the identity and have the prescribed anticommutator. -/
def AtAngle (T U : HermitianMat Qubit ℂ) (θ : ℝ) : Prop :=
  T.mat * T.mat = 1 ∧ U.mat * U.mat = 1 ∧
    T.mat * U.mat + U.mat * T.mat = (2 * Real.cos θ) • (1 : Matrix Qubit Qubit ℂ)

/-- Rotate the first axis toward the second by the specified angle in radians. -/
def tilted (P : Axes) (θ : ℝ) : HermitianMat Qubit ℂ :=
  Real.cos θ • P.z + Real.sin θ • P.x

lemma tilted_angle (P : Axes) (θ : ℝ) : AtAngle P.z (tilted P θ) θ := by
  refine ⟨P.zz, ?_, ?_⟩
  · calc
      _ = (Real.cos θ ^ 2 + Real.sin θ ^ 2) • (1 : Matrix Qubit Qubit ℂ) := by
        simp only [tilted, HermitianMat.mat_add, HermitianMat.mat_smul, Matrix.mul_add,
          Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, P.zz, P.xx, P.zx]
        module
      _ = _ := by rw [Real.cos_sq_add_sin_sq, one_smul]
  · simp only [tilted, HermitianMat.mat_add, HermitianMat.mat_smul, Matrix.mul_add,
      Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, P.zz, P.zx]
    module

/-- Length of the sum of two signed Bloch vectors separated by the specified angle. -/
def arm (θ a b : ℝ) : ℝ :=
  Real.sqrt ((a + b * Real.cos θ) ^ 2 + (b * Real.sin θ) ^ 2)

lemma arm_sq (θ a b : ℝ) :
    arm θ a b ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b * Real.cos θ) := by
  rw [arm, Real.sq_sqrt (by positivity)]
  have ht := congrArg (fun v : ℝ => b ^ 2 * v) (Real.sin_sq_add_cos_sq θ)
  change b ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) = b ^ 2 * 1 at ht
  linarith

lemma AtAngle.sum_length (h : AtAngle T U θ) (a b : ℝ) :
    HasLength (a • T + b • U) (arm θ a b) := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  rw [arm_sq]
  simp only [HermitianMat.mat_add, HermitianMat.mat_smul, Matrix.mul_add, Matrix.add_mul,
    Matrix.smul_mul, Matrix.mul_smul, h.1, h.2.1, eq_sub_of_add_eq h.2.2]
  module

lemma AtAngle.diff_length (h : AtAngle T U θ) (a b : ℝ) :
    HasLength (a • T - b • U) (arm θ a (-b)) := by
  simpa only [neg_smul, sub_eq_add_neg] using h.sum_length a (-b)

/-! ## B. Eliminating the square roots -/

/-- Eliminating both radicals is reversible when the sum of squared visibilities is at most two. -/
lemma lengths_scalar {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx2 : x ^ 2 = u + 2 * v) (hy2 : y ^ 2 = u - 2 * v) (hu : u ≤ 2) :
    x + y ≤ 2 ↔ u ≤ 1 + v ^ 2 := by
  have hp : (x * y) ^ 2 = u ^ 2 - 4 * v ^ 2 := by rw [mul_pow, hx2, hy2]; ring
  have hz : 0 ≤ x * y := mul_nonneg hx hy
  have he : x + y ≤ 2 ↔ x * y ≤ 2 - u := by
    constructor
    · intro h
      nlinarith [mul_nonneg (show 0 ≤ 2 - (x + y) by linarith)
        (show 0 ≤ 2 + (x + y) by linarith)]
    · intro h
      nlinarith [sq_nonneg (x + y - 2)]
  rw [he, ← sq_le_sq₀ hz (sub_nonneg.mpr hu)]
  constructor <;> intro h <;> nlinarith

/-- Sharp condition for two independently noisy qubit settings at any angle. -/
lemma angle_iff (h : AtAngle T U θ) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    (∃ (I : Type) (_ : Fintype I), HiddenPair I (noisy T a) (noisy U b)) ↔
      a ^ 2 + b ^ 2 ≤ 1 + (a * b * Real.cos θ) ^ 2 := by
  rw [lengths_iff (h.sum_length a b) (h.diff_length a b)]
  refine lengths_scalar (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (arm_sq θ a b) ?_ ?_
  · rw [arm_sq]
    ring
  · nlinarith [ha.1, ha.2, hb.1, hb.2]

/-! ## C. Equal visibility -/

/-- Solve the polynomial boundary without discarding the parallel or antiparallel case. -/
lemma equal_angle {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (θ : ℝ) :
    t ^ 2 + t ^ 2 ≤ 1 + (t * t * Real.cos θ) ^ 2 ↔
      t ≤ 1 / Real.sqrt (1 + |Real.sin θ|) := by
  have h0 := ht.1
  have h1 := ht.2
  have hs : 0 ≤ 1 - t ^ 2 := by nlinarith
  have hp : 0 < 1 + |Real.sin θ| := by positivity
  have htrig := congrArg (fun v : ℝ => t ^ 4 * v) (Real.sin_sq_add_cos_sq θ)
  change t ^ 4 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) = t ^ 4 * 1 at htrig
  calc
    _ ↔ t ^ 2 * |Real.sin θ| ≤ 1 - t ^ 2 := by
      rw [← sq_le_sq₀ (by positivity : 0 ≤ t ^ 2 * |Real.sin θ|) hs,
        mul_pow (t ^ 2) |Real.sin θ|, sq_abs]
      constructor <;> intro h <;> linarith
    _ ↔ _ := by
      rw [le_div_iff₀ (Real.sqrt_pos.2 hp), ← sq_le_sq₀
        (by positivity : 0 ≤ t * Real.sqrt (1 + |Real.sin θ|)) zero_le_one,
        mul_pow, Real.sq_sqrt hp.le]
      constructor <;> intro h <;> linarith

/-- At the critical visibility itself the two settings still have a finite model. -/
lemma angle_threshold (h : AtAngle T U θ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∃ (I : Type) (_ : Fintype I), HiddenPair I (noisy T t) (noisy U t)) ↔
      t ≤ 1 / Real.sqrt (1 + |Real.sin θ|) :=
  (angle_iff h ht ht).trans (equal_angle ht θ)

/-! ## D. Physical realization -/

/-- Every binary involution gives positive noisy blocks on the physical interval. -/
lemma involution_positive (h : T.mat * T.mat = 1) (ha : a ∈ Set.Icc (0 : ℝ) 1) (i : Bool) :
    0 ≤ noisy T a i := by
  have hl : HasLength (signedCoord a i • T) a := by
    refine ⟨ha.1, ?_⟩
    rw [HermitianMat.mat_smul, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul,
      ← pow_two, signed_sq]
  have hp := hl.shift_le ha.2
  rw [one_smul] at hp
  exact smul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) hp

/-- Local channels realizing the angle criterion leave a receiver without the flags at chance. -/
lemma angle_experiment (h : AtAngle T U θ) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ∃ L N : CPTPMap Qubit Bool,
      L.fromMES.rightBlock = noisy T a ∧ N.fromMES.rightBlock = noisy U b ∧
      ((∃ (I : Type) (_ : Fintype I), HiddenPair I L.fromMES.rightBlock N.fromMES.rightBlock) ↔
        a ^ 2 + b ^ 2 ≤ 1 + (a * b * Real.cos θ) ^ 2) ∧
      ∀ (O : Type*) [Fintype O] (E : POVM O Qubit),
        (E.remoteChannel (MState.pure (Ket.MES Qubit)) (fun s : Bool => if s then L else N)
          (CPTPMap.id (dIn := Qubit))).optimalGuessProb = 1 / 2 := by
  obtain ⟨L, hl⟩ := (CPTPMap.exists_fromMES_iff (noisy T a)).mpr
    ⟨involution_positive h.1 ha, noisy_total T a⟩
  obtain ⟨N, hn⟩ := (CPTPMap.exists_fromMES_iff (noisy U b)).mpr
    ⟨involution_positive h.2.1 hb, noisy_total U b⟩
  refine ⟨L, N, funext hl, funext hn, ?_, ?_⟩
  · rw [funext hl, funext hn, angle_iff h ha hb]
  · intro O _ E
    rw [POVM.optimalGuessProb_remoteChannel]
    simp

end Steering
