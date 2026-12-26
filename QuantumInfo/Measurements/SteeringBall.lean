/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.NoisySteering
import Mathlib.Tactic.Module

/-!
# Three orthogonal steering correlations

A common finite hidden ensemble forces three binary correlations into the unit ball.

## i. Overview

A third qubit observable anticommutes with each of the first two. Squaring an affine
combination cancels all three cross terms. Positivity then bounds any directional
combination of the correlations, even with three different stochastic response laws.

## ii. Key results

- `Steering.pauliTriad` supplies the concrete Z, X and Y observables.
- `Steering.ball_nonneg` proves positivity on the whole closed ball.
- `Steering.hidden_ball` bounds the correlations of arbitrary remote blocks.
- `Steering.necessary_ball` specializes the bound to independent white noise levels.

## iii. Table of contents

- A. Three binary observables
- B. The Bloch ball
- C. A common ensemble for three settings

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

/-! ## A. Three binary observables -/

/-- An orthogonal pair extended by a third traceless anticommuting qubit observable. -/
structure Triad extends Axes where
  y : HermitianMat Qubit ℂ
  ty : y.trace = 0
  yy : y.mat * y.mat = 1
  zy : z.mat * y.mat = -(y.mat * z.mat)
  xy : x.mat * y.mat = -(y.mat * x.mat)

/-- The Hermitian observable of the Pauli Y gate. -/
def yAxis : HermitianMat Qubit ℂ := ⟨Qubit.Y.val, by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Qubit.Y]⟩

/-- A concrete orthogonal triple, with the same first two axes as the disk theorem. -/
def pauliTriad : Triad where
  toAxes := pauliAxes
  y := yAxis
  ty := by
    rw [HermitianMat.trace_eq_re_trace]
    change RCLike.re (Qubit.Y.val.trace) = 0
    simp [Qubit.Y, Matrix.trace, Fin.sum_univ_two]
  yy := congrArg Subtype.val Qubit.Y_sq
  zy := by
    rw [← neg_mul]
    exact congrArg Subtype.val Qubit.Y_Z_anticomm
  xy := by
    rw [← neg_mul]
    exact congrArg Subtype.val Qubit.X_Y_anticomm

/-- Restrict the experiment to its first and third settings. -/
def Triad.zyAxes (P : Triad) : Axes := ⟨P.z, P.y, P.tz, P.ty, P.zz, P.yy, P.zy⟩

/-- Restrict the experiment to its second and third settings. -/
def Triad.xyAxes (P : Triad) : Axes := ⟨P.x, P.y, P.tx, P.ty, P.xx, P.yy, P.xy⟩

/-! ## B. The Bloch ball -/

/-- Twice the density matrix for the three signed Bloch coordinates. -/
def bloch (P : Triad) (a b c : ℝ) : HermitianMat Qubit ℂ :=
  plane P.toAxes a b + c • P.y

lemma bloch_trace (P : Triad) (a b c : ℝ) : (bloch P a b c).trace = 2 := by
  rw [bloch, HermitianMat.trace_add, plane_trace, HermitianMat.trace_smul, P.ty, mul_zero,
    add_zero]

/-- Squaring removes each pair of mixed terms by anticommutation. -/
lemma bloch_sq (P : Triad) (a b c : ℝ) :
    bloch P a b c ^ 2 = (1 + a ^ 2 + b ^ 2 + c ^ 2) • (1 : HermitianMat Qubit ℂ) +
      (2 * a) • P.z + (2 * b) • P.x + (2 * c) • P.y := by
  apply HermitianMat.ext
  simp only [bloch, plane, HermitianMat.mat_pow, HermitianMat.mat_add, HermitianMat.mat_one,
    HermitianMat.mat_smul, pow_two, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, P.zz, P.xx, P.yy, P.zx, P.zy, P.xy]
  module

/-- The square plus the radial slack is twice the original matrix. -/
lemma ball_nonneg (P : Triad) {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 ≤ 1) :
    0 ≤ bloch P a b c := by
  have he : bloch P a b c = (1 / 2 : ℝ) •
      (bloch P a b c ^ 2 + (1 - (a ^ 2 + b ^ 2 + c ^ 2)) • (1 : HermitianMat Qubit ℂ)) := by
    rw [bloch_sq, bloch, plane]
    module
  rw [he]
  exact smul_nonneg (by norm_num)
    (add_nonneg HermitianMat.sq_nonneg (smul_nonneg (sub_nonneg.mpr h) zero_le_one))

/-- A quadratic bound on the three expectations of any qubit state. -/
lemma triad_direction (P : Triad) (ρ : MState Qubit) (a b c : ℝ) :
    2 * (a * ρ.exp_val P.z + b * ρ.exp_val P.x + c * ρ.exp_val P.y) ≤
      1 + a ^ 2 + b ^ 2 + c ^ 2 := by
  have h := ρ.exp_val_nonneg (HermitianMat.sq_nonneg (A := bloch P (-a) (-b) (-c)))
  simp only [bloch_sq, MState.exp_val, HermitianMat.inner_add_right,
    HermitianMat.inner_smul_right, HermitianMat.inner_one, ρ.tr] at h
  unfold MState.exp_val
  linarith

/-! ## C. A common ensemble for three settings -/

/-- One ensemble of qubit states and three possibly randomized binary response laws. -/
def HiddenTriple (I : Type*) [Fintype I] (B C D : Bool → HermitianMat Qubit ℂ) : Prop :=
  ∃ (e : MEnsemble Qubit I) (r s t : I → ProbDistribution Bool),
    response e r = B ∧ response e s = C ∧ response e t = D

/-- Response biases can only reduce the squared lengths of the three coefficients. -/
lemma randomized_triad (P : Triad) (ρ : MState Qubit) (r s t : ProbDistribution Bool)
    (a b c : ℝ) :
    2 * (a * (bias r * ρ.exp_val P.z) + b * (bias s * ρ.exp_val P.x) +
      c * (bias t * ρ.exp_val P.y)) ≤ 1 + a ^ 2 + b ^ 2 + c ^ 2 := by
  have h := triad_direction P ρ (a * bias r) (b * bias s) (c * bias t)
  rw [mul_pow, mul_pow, mul_pow] at h
  linarith [mul_le_mul_of_nonneg_left (bias_sq r) (sq_nonneg a),
    mul_le_mul_of_nonneg_left (bias_sq s) (sq_nonneg b),
    mul_le_mul_of_nonneg_left (bias_sq t) (sq_nonneg c)]

variable {I : Type*} [Fintype I] {B C D : Bool → HermitianMat Qubit ℂ}

/-- Linear steering inequality in every direction for one common finite model. -/
lemma hidden_triad_direction (P : Triad) (h : HiddenTriple I B C D) (a b c : ℝ) :
    2 * (a * corr P.z B + b * corr P.x C + c * corr P.y D) ≤
      1 + a ^ 2 + b ^ 2 + c ^ 2 := by
  obtain ⟨e, r, s, t, rfl, rfl, rfl⟩ := h
  rw [corr_response, corr_response, corr_response, Finset.mul_sum _ _ a,
    Finset.mul_sum _ _ b, Finset.mul_sum _ _ c, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  calc
    _ ≤ ∑ i, (e.distr i : ℝ) * (1 + a ^ 2 + b ^ 2 + c ^ 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := mul_le_mul_of_nonneg_left
        (randomized_triad P (e.states i) (r i) (s i) (t i) a b c) (e.distr i).2.1
      linarith
    _ = _ := by rw [← Finset.sum_mul, ProbDistribution.normalized, one_mul]

/-- The three observed correlations of any finite hidden model lie in the closed ball. -/
lemma hidden_ball (P : Triad) (h : HiddenTriple I B C D) :
    corr P.z B ^ 2 + corr P.x C ^ 2 + corr P.y D ^ 2 ≤ 1 := by
  linarith [hidden_triad_direction P h (corr P.z B) (corr P.x C) (corr P.y D)]

/-- White noise with independent visibilities must satisfy the same ball inequality. -/
lemma necessary_ball (P : Triad) {a b c : ℝ}
    (h : HiddenTriple I (noisy P.z a) (noisy P.x b) (noisy P.y c)) :
    a ^ 2 + b ^ 2 + c ^ 2 ≤ 1 := by
  have ht := hidden_ball P h
  rwa [noisy_corr P.z P.zz, noisy_corr P.x P.xx, noisy_corr P.y P.yy] at ht

end Steering
