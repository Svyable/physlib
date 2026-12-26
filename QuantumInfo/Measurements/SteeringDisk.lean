/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.HiddenStateWitness
public import QuantumInfo.States.Pure.Qubit
import Mathlib.Tactic.Module

/-!
# A two-setting steering inequality

Every finite local hidden state model has a correlation vector in the closed unit disk.

## i. Overview

The receiver tests two anticommuting qubit observables. For each hidden label,
positivity of a squared Hermitian matrix bounds both expectations simultaneously.
Randomized binary responses independently attenuate these expectations. Averaging
the resulting bound gives a witness directly in terms of subnormalized blocks.

## ii. Key results

- `Steering.pauliAxes` gives the concrete Pauli Z and X settings.
- `Steering.disk_nonneg` certifies the matrices used for hidden states.
- `Steering.hidden_disk` bounds observable correlations for arbitrary finite models.

## iii. Table of contents

- A. Orthogonal qubit axes
- B. Positivity and expectation bounds
- C. Observed correlations
- D. The hidden state inequality

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

/-! ## A. Orthogonal qubit axes -/

/-- Traceless binary qubit observables with orthogonal Bloch directions. -/
structure Axes where
  z : HermitianMat Qubit ℂ
  x : HermitianMat Qubit ℂ
  tz : z.trace = 0
  tx : x.trace = 0
  zz : z.mat * z.mat = 1
  xx : x.mat * x.mat = 1
  zx : z.mat * x.mat = -(x.mat * z.mat)

/-- The Hermitian observable associated to the Pauli Z gate. -/
def zAxis : HermitianMat Qubit ℂ := ⟨Qubit.Z.val, by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Qubit.Z, Matrix.conjTranspose_apply]⟩

/-- The Hermitian observable associated to the Pauli X gate. -/
def xAxis : HermitianMat Qubit ℂ := ⟨Qubit.X.val, by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Qubit.X, Matrix.conjTranspose_apply]⟩

/-- The usual pair of computational and complementary qubit observables. -/
def pauliAxes : Axes where
  z := zAxis
  x := xAxis
  tz := by
    rw [HermitianMat.trace_eq_re_trace]
    change RCLike.re (Qubit.Z.val.trace) = 0
    simp [Qubit.Z, Matrix.trace, Fin.sum_univ_two]
  tx := by
    rw [HermitianMat.trace_eq_re_trace]
    change RCLike.re (Qubit.X.val.trace) = 0
    simp [Qubit.X, Matrix.trace, Fin.sum_univ_two]
  zz := congrArg Subtype.val Qubit.Z_sq
  xx := congrArg Subtype.val Qubit.X_sq
  zx := by
    rw [← neg_mul]
    exact congrArg Subtype.val Qubit.Z_X_anticomm

/-! ## B. Positivity and expectation bounds -/

/-- Twice the density matrix with in-plane Bloch coordinates `a` and `b`. -/
def plane (P : Axes) (a b : ℝ) : HermitianMat Qubit ℂ :=
  1 + a • P.z + b • P.x

lemma plane_trace (P : Axes) (a b : ℝ) : (plane P a b).trace = 2 := by
  simp [plane, HermitianMat.trace_add, HermitianMat.trace_smul, HermitianMat.trace_one,
    P.tz, P.tx, Qubit]

/-- The mixed terms cancel by anticommutation. -/
lemma plane_sq (P : Axes) (a b : ℝ) :
    plane P a b ^ 2 =
      (1 + a ^ 2 + b ^ 2) • (1 : HermitianMat Qubit ℂ) + (2 * a) • P.z + (2 * b) • P.x := by
  apply HermitianMat.ext
  simp only [plane, HermitianMat.mat_pow, HermitianMat.mat_add, HermitianMat.mat_one,
    HermitianMat.mat_smul, pow_two, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, P.zz, P.xx, P.zx]
  module

/-- Inside the closed disk the matrix is half a square plus a nonnegative multiple
of the identity. This proof also covers the rank-one boundary. -/
lemma disk_nonneg (P : Axes) {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 1) : 0 ≤ plane P a b := by
  have he : plane P a b = (1 / 2 : ℝ) •
      (plane P a b ^ 2 + (1 - (a ^ 2 + b ^ 2)) • (1 : HermitianMat Qubit ℂ)) := by
    rw [plane_sq, plane]
    module
  rw [he]
  exact smul_nonneg (by norm_num)
    (add_nonneg (HermitianMat.sq_nonneg _) (smul_nonneg (sub_nonneg.mpr h) zero_le_one))

/-- The quadratic bound holds in every direction, including directions outside the disk. -/
lemma direction_bound (P : Axes) (ρ : MState Qubit) (a b : ℝ) :
    2 * (a * ρ.exp_val P.z + b * ρ.exp_val P.x) ≤ 1 + a ^ 2 + b ^ 2 := by
  have h := ρ.exp_val_nonneg (HermitianMat.sq_nonneg (plane P (-a) (-b)))
  rw [plane_sq, MState.exp_val, HermitianMat.inner_add_right, HermitianMat.inner_add_right,
    HermitianMat.inner_smul_right, HermitianMat.inner_smul_right, HermitianMat.inner_smul_right,
    HermitianMat.inner_one, ρ.tr] at h
  unfold MState.exp_val
  linarith

/-! ## C. Observed correlations -/

/-- Trace pairing of a subnormalized block with a receiver observable. -/
def probe (T : HermitianMat Qubit ℂ) : HermitianMat Qubit ℂ →ₗ[ℝ] ℝ :=
  (HermitianMat.innerₗ (R := ℝ)).flip T

/-- Signed correlation of the two binary outcomes, keeping the branch probabilities. -/
def corr (T : HermitianMat Qubit ℂ) (B : Bool → HermitianMat Qubit ℂ) : ℝ :=
  probe T (B true) - probe T (B false)

/-- Expected sign of a stochastic binary response. -/
def bias (p : ProbDistribution Bool) : ℝ := (p true : ℝ) - (p false : ℝ)

lemma bias_sq (p : ProbDistribution Bool) : bias p ^ 2 ≤ 1 := by
  have h : -1 ≤ bias p ∧ bias p ≤ 1 := by
    unfold bias
    constructor <;> linarith [(p true).2.1, (p true).2.2, (p false).2.1, (p false).2.2]
  nlinarith [h.1, h.2]

variable {I : Type*} [Fintype I]

/-- Each label contributes its probability times its response bias and expectation. -/
lemma corr_response (T : HermitianMat Qubit ℂ) (e : MEnsemble Qubit I)
    (r : I → ProbDistribution Bool) :
    corr T (response e r) =
      ∑ i, (e.distr i : ℝ) * (bias (r i) * (e.states i).exp_val T) := by
  unfold corr response
  rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  change mass e r i true * (e.states i).exp_val T -
    mass e r i false * (e.states i).exp_val T = _
  unfold mass bias
  ring

/-! ## D. The hidden state inequality -/

/-- Independent randomization of the two responses preserves the quadratic bound. -/
lemma randomized_bound (P : Axes) (ρ : MState Qubit) (r s : ProbDistribution Bool) (a b : ℝ) :
    2 * (a * (bias r * ρ.exp_val P.z) + b * (bias s * ρ.exp_val P.x)) ≤
      1 + a ^ 2 + b ^ 2 := by
  have h := direction_bound P ρ (a * bias r) (b * bias s)
  rw [mul_pow, mul_pow] at h
  linarith [mul_le_mul_of_nonneg_left (bias_sq r) (sq_nonneg a),
    mul_le_mul_of_nonneg_left (bias_sq s) (sq_nonneg b)]

/-- A directional steering inequality for arbitrary subnormalized receiver blocks. -/
lemma hidden_direction (P : Axes) {B C : Bool → HermitianMat Qubit ℂ}
    (h : HiddenPair I B C) (a b : ℝ) :
    2 * (a * corr P.z B + b * corr P.x C) ≤ 1 + a ^ 2 + b ^ 2 := by
  obtain ⟨e, r, s, rfl, rfl⟩ := h
  rw [corr_response, corr_response, Finset.mul_sum, Finset.mul_sum _ _ b,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  calc
    _ ≤ ∑ i, (e.distr i : ℝ) * (1 + a ^ 2 + b ^ 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := mul_le_mul_of_nonneg_left (randomized_bound P (e.states i) (r i) (s i) a b)
        (e.distr i).2.1
      linarith
    _ = _ := by rw [← Finset.sum_mul, ProbDistribution.normalized, one_mul]

/-- Every common finite hidden ensemble obeys the disk inequality, even with stochastic
responses and arbitrary mixed states. -/
lemma hidden_disk (P : Axes) {B C : Bool → HermitianMat Qubit ℂ}
    (h : HiddenPair I B C) : corr P.z B ^ 2 + corr P.x C ^ 2 ≤ 1 := by
  linarith [hidden_direction P h (corr P.z B) (corr P.x C)]

end Steering
