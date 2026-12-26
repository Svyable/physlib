/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.JointSteering
import Mathlib.Tactic.Module

/-!
# A sum of lengths criterion for binary qubit steering

The two diagonal differences of a joint table determine the exact cost in probability mass.

## i. Overview

For unbiased binary settings, the two differences are one quarter of the sum
and difference of their visibility-scaled observables. If the corresponding
lengths are `r` and `s`, positivity forces the two pairs of cells to have total
trace at least `r / 2` and `s / 2`. Conversely we allocate the minimum to the
first pair and the remaining mass to the other. Zero lengths are allowed.

## ii. Key results

- `Steering.difference_cost` bounds the weight of two positive blocks.
- `Steering.joint_of_lengths` constructs the four positive blocks.
- `Steering.lengths_iff` characterizes finite hidden state models.

## iii. Table of contents

- A. Matrix length and positivity
- B. Necessity from a positive table
- C. Construction of the joint blocks

## iv. References

* None.

-/

@[expose] public section

noncomputable section

open scoped ComplexOrder

namespace Steering

variable {T U : HermitianMat Qubit ℂ} {r s : ℝ}

/-! ## A. Matrix length and positivity -/

/-- For a traceless qubit observable this is its Bloch length. -/
def HasLength (A : HermitianMat Qubit ℂ) (r : ℝ) : Prop :=
  0 ≤ r ∧ A.mat * A.mat = r ^ 2 • (1 : Matrix Qubit Qubit ℂ)

lemma HasLength.neg (h : HasLength T r) : HasLength (-T) r := by
  refine ⟨h.1, ?_⟩
  rw [HermitianMat.mat_neg, neg_mul_neg, h.2]

/-- The shift by the length is positive, including for the zero observable. -/
lemma HasLength.shift (h : HasLength T r) : 0 ≤ r • (1 : HermitianMat Qubit ℂ) + T := by
  rcases h.1.eq_or_lt with he | hp
  · subst r
    have ht : T = 0 := by
      apply HermitianMat.ext
      rw [HermitianMat.mat_zero]
      apply Matrix.self_mul_conjTranspose_eq_zero.mp
      rw [T.H.eq, h.2, zero_pow (by decide : 2 ≠ 0), zero_smul]
    simp [ht]
  · have hs : (r • (1 : HermitianMat Qubit ℂ) + T) ^ 2 =
        (2 * r) • (r • (1 : HermitianMat Qubit ℂ) + T) := by
      apply HermitianMat.ext
      rw [HermitianMat.mat_pow, pow_two]
      simp only [HermitianMat.mat_smul, HermitianMat.mat_add, HermitianMat.mat_one,
        Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, h.2]
      module
    have hz := smul_nonneg (by positivity : 0 ≤ (2 * r)⁻¹)
      (HermitianMat.sq_nonneg (A := r • (1 : HermitianMat Qubit ℂ) + T))
    rwa [hs, inv_smul_smul₀ (by positivity : 2 * r ≠ 0)] at hz

lemma HasLength.shift_le (h : HasLength T r) (hs : r ≤ s) :
    0 ≤ s • (1 : HermitianMat Qubit ℂ) + T := by
  rw [show s = (s - r) + r by ring, add_smul, add_assoc]
  exact add_nonneg (smul_nonneg (sub_nonneg.mpr hs) zero_le_one) h.shift

lemma HasLength.pairing (h : HasLength T r) : probe T T = 2 * r ^ 2 := by
  change Inner.inner ℝ T T = _
  have hs : T ^ 2 = r ^ 2 • (1 : HermitianMat Qubit ℂ) := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_pow, pow_two, h.2, HermitianMat.mat_smul, HermitianMat.mat_one]
  calc
    _ = (T ^ 2).trace := by
      rw [HermitianMat.inner_eq_re_trace, HermitianMat.trace_eq_re_trace,
        HermitianMat.mat_pow, pow_two]
    _ = _ := by rw [hs, HermitianMat.trace_smul, HermitianMat.trace_one]; simp [Qubit, mul_comm]

/-! ## B. Necessity from a positive table -/

/-- A difference equal to a quarter of the observable needs at least half its length
in total probability, independently of the decomposition into positive blocks. -/
lemma difference_cost {G H : HermitianMat Qubit ℂ} (h : HasLength T r)
    (hg : 0 ≤ G) (hh : 0 ≤ H) (hd : G - H = (1 / 4 : ℝ) • T) :
    r ≤ 2 * (G.trace + H.trace) := by
  have h₁ := HermitianMat.inner_ge_zero hg h.neg.shift
  have h₂ := HermitianMat.inner_ge_zero hh h.shift
  rw [HermitianMat.inner_add_right, HermitianMat.inner_smul_right, HermitianMat.inner_one,
    HermitianMat.inner_neg_right] at h₁
  rw [HermitianMat.inner_add_right, HermitianMat.inner_smul_right, HermitianMat.inner_one] at h₂
  have he := congrArg (probe T) hd
  rw [map_sub, map_smul, smul_eq_mul, h.pairing] at he
  change Inner.inner ℝ G T - Inner.inner ℝ H T = _ at he
  rcases h.1.eq_or_lt with hz | hp
  · rw [← hz]
    exact mul_nonneg (by norm_num) (add_nonneg (HermitianMat.trace_nonneg hg)
      (HermitianMat.trace_nonneg hh))
  · apply le_of_mul_le_mul_left _ hp
    linarith

variable {a b : ℝ}

/-- The diagonal and off-diagonal pairs share a total probability budget of one. -/
lemma lengths_necessary {I : Type*} [Fintype I]
    (hp : HasLength (a • T + b • U) r) (hm : HasLength (a • T - b • U) s)
    (model : HiddenPair I (noisy T a) (noisy U b)) : r + s ≤ 2 := by
  obtain ⟨J, hj, hr, hc⟩ := joint_of_hidden model
  have hd : J true true - J false false = (1 / 4 : ℝ) • (a • T + b • U) := by
    calc
      _ = noisy T a true - noisy U b false := by rw [← hr, ← hc]; module
      _ = _ := by simp [noisy, signedCoord]; module
  have ho : J true false - J false true = (1 / 4 : ℝ) • (a • T - b • U) := by
    calc
      _ = noisy T a true - noisy U b true := by rw [← hr, ← hc]; module
      _ = _ := by simp [noisy, signedCoord]; module
  have ht := noisy_total T a
  rw [Fintype.sum_bool, ← hr, ← hr] at ht
  have he := congrArg HermitianMat.trace ht
  simp only [HermitianMat.trace_add, MState.tr] at he
  linarith [difference_cost hp (hj _ _) (hj _ _) hd, difference_cost hm (hj _ _) (hj _ _) ho]

/-! ## C. Construction of the joint blocks -/

/-- Split the scalar weight between pairs of opposite Bloch vectors. -/
def jointCell (A B : HermitianMat Qubit ℂ) (r : ℝ) :
    Bool → Bool → HermitianMat Qubit ℂ
  | true, true => (1 / 8 : ℝ) • (r • (1 : HermitianMat Qubit ℂ) + (A + B))
  | true, false => (1 / 8 : ℝ) • ((2 - r) • (1 : HermitianMat Qubit ℂ) + (A - B))
  | false, true => (1 / 8 : ℝ) • ((2 - r) • (1 : HermitianMat Qubit ℂ) + -(A - B))
  | false, false => (1 / 8 : ℝ) • (r • (1 : HermitianMat Qubit ℂ) + -(A + B))

lemma joint_of_lengths (hp : HasLength (a • T + b • U) r)
    (hm : HasLength (a • T - b • U) s) (h : r + s ≤ 2) :
    JointBlocks (noisy T a) (noisy U b) := by
  refine ⟨jointCell (a • T) (b • U) r, ?_, ?_, ?_⟩
  · intro i j
    have hl : s ≤ 2 - r := by linarith
    cases i <;> cases j
    · exact smul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) hp.neg.shift
    · exact smul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) (hm.neg.shift_le hl)
    · exact smul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) (hm.shift_le hl)
    · exact smul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) hp.shift
  · intro i
    cases i <;> simp [jointCell, noisy, signedCoord] <;> module
  · intro j
    cases j <;> simp [jointCell, noisy, signedCoord] <;> module

/-- The sum of the lengths controls existence of a common hidden state model. -/
lemma lengths_iff (hp : HasLength (a • T + b • U) r) (hm : HasLength (a • T - b • U) s) :
    (∃ (I : Type) (_ : Fintype I), HiddenPair I (noisy T a) (noisy U b)) ↔ r + s ≤ 2 := by
  constructor
  · rintro ⟨I, inst, model⟩
    exact lengths_necessary hp hm model
  · intro h
    refine ⟨Bool × Bool, inferInstance, hidden_of_joint (joint_of_lengths hp hm h) ?_⟩
    rw [← Fintype.sum_bool (noisy T a), noisy_total, MState.tr]

end Steering
