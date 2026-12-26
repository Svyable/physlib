/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringCardinality
public import QuantumInfo.Measurements.SteeringLengths
import Mathlib.Tactic.Module

/-!
# A geometric median for qubit steering

A minimizing translation balances the unit directions of the four signed observables.

## i. Overview

The sum of distances has a minimum on a sufficiently large closed ball.
If none of the translated points is zero, a quadratic upper bound on distance
forces the unit directions to sum to zero. In the zero case no balancing is needed.

## ii. Key results

- `Steering.median_exists` constructs a minimizing translation.
- `Steering.median_balance` proves the equilibrium identity without differentiation.

## iii. Table of contents

- A. Existence
- B. Balance
- C. Scalar radii

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## A. Existence -/

lemma median_exists [FiniteDimensional ℝ E] (S : Fin 4 → E) :
    ∃ x : E, ∀ y : E, ∑ i, ‖x + S i‖ ≤ ∑ i, ‖y + S i‖ := by
  let f (x : E) := ∑ i, ‖x + S i‖
  have hf : Continuous f := by unfold f; fun_prop
  let K := Metric.closedBall (0 : E) (f 0 + ‖S 0‖)
  have h0 : (0 : E) ∈ K := Metric.mem_closedBall_self
    (add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _))
  obtain ⟨x, _, hx⟩ := (isCompact_closedBall _ _).exists_isMinOn ⟨0, h0⟩ hf.continuousOn
  refine ⟨x, fun y => ?_⟩
  by_cases hy : y ∈ K
  · exact hx hy
  · have ht : f 0 + ‖S 0‖ < ‖y‖ := by simpa [K, Metric.mem_closedBall] using hy
    have hb := norm_sub_le (y + S 0) (S 0)
    rw [add_sub_cancel_right] at hb
    have he : ‖y + S 0‖ ≤ f y := Finset.single_le_sum
      (f := fun i => ‖y + S i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ 0)
    exact (hx h0).trans (show f 0 ≤ f y by linarith)

/-! ## B. Balance -/

lemma distance_majorant (x y : E) (hx : 0 < ‖x‖) :
    2 * (‖x - y‖ - ‖x‖) ≤ ‖x‖⁻¹ * ‖y‖ ^ 2 - 2 * inner ℝ (‖x‖⁻¹ • x) y := by
  rw [real_inner_smul_left, mul_left_comm (2 : ℝ), ← mul_sub, ← div_eq_inv_mul, le_div_iff₀ hx]
  linarith [norm_sub_sq_real x y, sq_nonneg (‖x - y‖ - ‖x‖)]

lemma median_balance (V : Fin 4 → E) (hp : ∀ i, 0 < ‖V i‖)
    (h : ∀ y : E, ∑ i, ‖V i‖ ≤ ∑ i, ‖V i - y‖) :
    ∑ i, ‖V i‖⁻¹ • V i = 0 := by
  let t := ∑ i, ‖V i‖⁻¹
  let U := ∑ i, ‖V i‖⁻¹ • V i
  have ht : 0 < t := Finset.sum_pos (fun i _ => inv_pos.mpr (hp i)) Finset.univ_nonempty
  let y := t⁻¹ • U
  have hu : U = t • y := (smul_inv_smul₀ ht.ne' U).symm
  have hm : 0 ≤ t * ‖y‖ ^ 2 - 2 * inner ℝ U y := by
    have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => distance_majorant (V i) y (hp i)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, ← sum_inner] at hs
    exact (mul_nonneg (by norm_num) (sub_nonneg.mpr (h y))).trans hs
  rw [hu, real_inner_smul_left, real_inner_self_eq_norm_sq] at hm
  have hy : y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (nonpos_of_mul_nonpos_right (by linarith : t * ‖y‖ ^ 2 ≤ 0) ht) (sq_nonneg _)))
  exact hu.trans (by rw [hy, smul_zero])

/-! ## C. Scalar radii -/

variable {T : HermitianMat Qubit ℂ} {r : ℝ}

/-- The Euclidean norm divided by the radius of the identity matrix. -/
def radial (X : HermitianMat Qubit ℂ) : ℝ := ‖X‖ / Real.sqrt 2

lemma radial_le (h : InRadius T r) : radial T ≤ r := by
  have ht := add_nonneg h.1 h.2
  have he := HermitianMat.trace_nonneg ht
  simp only [HermitianMat.trace_add, HermitianMat.trace_sub, HermitianMat.trace_smul,
    HermitianMat.trace_one, Qubit, Fintype.card_fin, Nat.cast_ofNat] at he
  have hr : 0 ≤ r := by linarith
  have hp := HermitianMat.inner_ge_zero h.1 h.2
  rw [HermitianMat.inner_add_left, HermitianMat.inner_sub_left, HermitianMat.inner_sub_left,
    HermitianMat.inner_comm T (r • (1 : HermitianMat Qubit ℂ)), real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr,
    HermitianMat.norm_one] at hp
  rw [radial, div_le_iff₀ (by positivity), ← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  simp only [Qubit, Fintype.card_fin, Nat.cast_ofNat] at hp
  linarith

lemma traceless_square (M : Matrix (Fin 2) (Fin 2) ℂ) (hm : M.trace = 0) :
    M * M = ((M * M).trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply] at hm
  have hh : M 0 0 = -M 1 1 := eq_neg_of_add_eq_zero_left hm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, hh] <;> ring

lemma radial_length (h : T.trace = 0) : HasLength T (radial T) := by
  have hs : (↑(‖T‖ ^ 2) : ℂ) = (T.mat * T.mat).trace := by
    rw [← real_inner_self_eq_norm_sq]
    exact HermitianMat.inner_eq_trace_rc T T
  refine ⟨by unfold radial; positivity, ?_⟩
  rw [traceless_square T.mat (T.trace_eq_zero_iff.mp h), radial, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← hs, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_div, Complex.coe_smul]

end Steering
