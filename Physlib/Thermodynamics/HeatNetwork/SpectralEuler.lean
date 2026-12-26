/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.Thermodynamics.HeatNetwork.VariableEuler
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Exact spectral products for finite heat networks

## i. Overview

The native heat generator is self-adjoint in the capacity-weighted pairing.
The real symmetric capacity-conjugated matrix supplies a complete eigenbasis.
Each spectral coordinate of an actual variable-step Euler trajectory is multiplied
by the exact finite product of its factors. For summable increments, the product
has a limit, and its limit is zero exactly when a factor vanishes.

This is a discrete theorem, with no continuous-time approximation claim.

## ii. Key results

- `generator_pair_comm`: weighted self-adjointness.
- `spectralMatrix_hermitian`: symmetric capacity conjugation.
- `mode_product`: exact progression of a physical eigenmode.
- `mode_product_limit_zero_iff`: finite-total-time elimination criterion.

## iii. Table of contents

- A. Physical generator and its pairing
- B. Symmetric matrix and eigenmodes
- C. Exact modal products
- D. Native finite-time elimination example

## iv. References

Native finite heat balance and explicit Euler update in
`Physlib.Thermodynamics.HeatNetwork`; Mathlib's Hermitian spectral theorem and
absolute convergence criterion for infinite products.
-/

@[expose] public section

open scoped Matrix BigOperators
open Finset Filter Topology

namespace Thermodynamics.HeatNetwork

noncomputable section

variable {ι : Type*} [Fintype ι] (N : HeatNetwork ι)

/-! ## A. Physical generator and its pairing -/

/-- The positive-sign generator of the physical heat network. -/
def generator (T : ι → ℝ) (i : ι) : ℝ := -N.inflow T i / N.capacity i

/-- Capacity-weighted pairing of two temperature vectors. -/
def weightedPair (U V : ι → ℝ) : ℝ := ∑ i, N.capacity i * U i * V i

/-- Weighted symmetry of the native heat generator. -/
lemma generator_pair_comm (U V : ι → ℝ) :
    N.weightedPair U (N.generator V) = N.weightedPair (N.generator U) V := by
  have h (X Y : ι → ℝ) : N.weightedPair X (N.generator Y) =
      -(∑ i, X i * N.inflow Y i) := by
    rw [weightedPair, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    unfold generator
    field_simp [(N.capacity_pos i).ne']
  have hsym : (∑ i, U i * N.inflow V i) = ∑ i, V i * N.inflow U i := by
    unfold inflow
    simp only [mul_sum, mul_sub, sum_sub_distrib]
    congr 1
    · rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [N.conductance_symm j i]
      ring
    · apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
  rw [h, hsym, ← h]
  unfold weightedPair
  apply sum_congr rfl
  intro i _
  ring

/-- An eigenmode at nonzero eigenvalue carries zero total heat. -/
lemma eigenmode_heat_zero (v : ι → ℝ) (lam : ℝ) (hl : lam ≠ 0)
    (hv : ∀ i, N.generator v i = lam * v i) : N.heat v = 0 := by
  have he : (∑ i, N.capacity i * N.generator v i) = 0 := by
    rw [← neg_zero, ← N.sum_inflow_eq_zero v, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    unfold generator
    field_simp [(N.capacity_pos i).ne']
  simp only [hv, ← mul_assoc] at he
  have hsum : (∑ i, N.capacity i * lam * v i) = lam * N.heat v := by
    rw [heat, mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [hsum] at he
  exact (mul_eq_zero.mp he).resolve_left hl

/-- The diagonal quadratic form of the generator is the physical dissipation. -/
lemma generator_pair_self (v : ι → ℝ) :
    N.weightedPair v (N.generator v) = N.dissipation v := by
  have h := N.sum_deviation_mul_inflow 0 v
  simp only [sub_zero] at h
  rw [← neg_neg (N.dissipation v), ← h, weightedPair, ← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  unfold generator
  field_simp [(N.capacity_pos i).ne']

/-- Null eigenmodes on connected networks are constant. -/
lemma null_mode_constant (v : ι → ℝ) (hconn : N.Connected)
    (hv : ∀ i, N.generator v i = 0) (i j : ι) : v i = v j := by
  have hd : N.dissipation v = 0 := by
    rw [← N.generator_pair_self]
    simp [weightedPair, hv]
  exact N.eq_of_dissipation_eq_zero hd (hconn i j)

/-! ## B. Symmetric matrix and eigenmodes -/

variable [DecidableEq ι]

/-- Positive square root of the physical heat capacity. -/
def capacityRoot (i : ι) : ℝ := Real.sqrt (N.capacity i)

omit [Fintype ι] [DecidableEq ι] in
lemma capacityRoot_pos (i : ι) : 0 < N.capacityRoot i :=
  Real.sqrt_pos.2 (N.capacity_pos i)

omit [Fintype ι] [DecidableEq ι] in
lemma capacityRoot_sq (i : ι) : N.capacityRoot i ^ 2 = N.capacity i :=
  Real.sq_sqrt (N.capacity_pos i).le

/-- The ordinary symmetric matrix conjugate to the physical generator. -/
def spectralMatrix : Matrix ι ι ℝ := fun i j =>
  if j = i then N.exitRate i
  else -N.conductance i j / (N.capacityRoot i * N.capacityRoot j)

lemma spectralMatrix_hermitian : N.spectralMatrix.IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  by_cases he : j = i
  · subst j
    simp [spectralMatrix]
  · simp only [spectralMatrix, he, Ne.symm he, if_false, star_trivial]
    rw [N.conductance_symm j i, mul_comm (N.capacityRoot j)]

/-- The symmetric matrix applied to capacity-scaled temperatures is exactly
the capacity-scaled physical generator. -/
lemma spectralMatrix_mulVec (T : ι → ℝ) (i : ι) :
    (N.spectralMatrix *ᵥ (fun j => N.capacityRoot j * T j)) i =
      N.capacityRoot i * N.generator T i := by
  have he (j : ι) : N.spectralMatrix i j * (N.capacityRoot j * T j) =
      (if j = i then N.exitRate i * (N.capacityRoot i * T i) else 0) -
        N.capacityRoot i * (N.eulerRate i j * T j) := by
    by_cases h : j = i
    · subst j
      simp [spectralMatrix, eulerRate]
    · simp only [spectralMatrix, eulerRate, h, if_false, zero_sub]
      rw [← N.capacityRoot_sq i]
      field_simp [(N.capacityRoot_pos i).ne', (N.capacityRoot_pos j).ne']
      ring
  simp only [Matrix.mulVec, dotProduct, he, sum_sub_distrib, sum_ite_eq', mem_univ,
    ite_true, ← mul_sum]
  have hi := N.eulerKernel_mulVec 1 T i
  simp only [Matrix.mulVec, dotProduct, eulerKernel, add_mul, sum_add_distrib,
    ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, mul_assoc, ← mul_sum] at hi
  simp only [one_mul] at hi
  unfold generator
  nlinarith only [congrArg (fun x : ℝ => N.capacityRoot i * x) hi]

/-- The physical eigenvectors are obtained by undoing capacity scaling. -/
def physicalMode (k : ι) (i : ι) : ℝ :=
  N.spectralMatrix_hermitian.eigenvectorBasis k i / N.capacityRoot i

/-- The corresponding real eigenvalue. -/
def physicalEigenvalue (k : ι) : ℝ :=
  N.spectralMatrix_hermitian.eigenvalues k

lemma physicalMode_eigen (k i : ι) :
    N.generator (N.physicalMode k) i = N.physicalEigenvalue k * N.physicalMode k i := by
  have hs (j : ι) : N.capacityRoot j * N.physicalMode k j =
      N.spectralMatrix_hermitian.eigenvectorBasis k j := by
    unfold physicalMode
    field_simp [(N.capacityRoot_pos j).ne']
  have hm := N.spectralMatrix_mulVec (N.physicalMode k) i
  simp_rw [hs] at hm
  rw [N.spectralMatrix_hermitian.mulVec_eigenvectorBasis] at hm
  change N.physicalEigenvalue k *
    N.spectralMatrix_hermitian.eigenvectorBasis k i = _ at hm
  unfold physicalMode
  apply (mul_left_cancel₀ (N.capacityRoot_pos i).ne')
  rw [← hm]
  field_simp [(N.capacityRoot_pos i).ne']
  ring

/-! ## C. Exact modal products -/

omit [DecidableEq ι] in
/-- Each weighted eigenmode coordinate is multiplied by a scalar Euler factor. -/
lemma mode_step (v T : ι → ℝ) (lam h : ℝ)
    (hv : ∀ i, N.generator v i = lam * v i) :
    N.weightedPair v (fun i => T i + h * (N.inflow T i / N.capacity i)) =
      (1 - lam * h) * N.weightedPair v T := by
  have he : N.weightedPair v (fun i => T i + h * (N.inflow T i / N.capacity i)) =
      N.weightedPair v T - h * N.weightedPair v (N.generator T) := by
    unfold weightedPair generator
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [he, N.generator_pair_comm]
  unfold weightedPair
  simp only [hv]
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

omit [DecidableEq ι] in
/-- Exact spectral coordinate at every step of the actual physical recurrence. -/
lemma mode_product (v : ι → ℝ) (lam : ℝ) (hv : ∀ i, N.generator v i = lam * v i)
    (h : ℕ → ℝ) (T : ℕ → ι → ℝ)
    (ht : ∀ n i, T (n + 1) i = T n i + h n * (N.inflow (T n) i / N.capacity i)) :
    ∀ n, N.weightedPair v (T n) =
      (∏ k ∈ range n, (1 - lam * h k)) * N.weightedPair v (T 0) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have he : T (n + 1) = fun i => T n i + h n *
        (N.inflow (T n) i / N.capacity i) := funext (ht n)
    rw [he, N.mode_step v (T n) lam (h n) hv, ih, prod_range_succ]
    ring

/-- Under finite absolute total step size, the scalar mode product converges. -/
lemma mode_product_tendsto (h : ℕ → ℝ) (lam : ℝ)
    (hs : Summable fun n => ‖h n‖) :
    Tendsto (fun n => ∏ k ∈ range n, (1 - lam * h k)) atTop
      (𝓝 (∏' k, (1 - lam * h k))) := by
  have hs' : Summable fun n => ‖lam * h n‖ := by
    simpa only [norm_mul] using hs.mul_left ‖lam‖
  exact (multipliable_one_sub_of_summable hs').hasProd.tendsto_prod_nat

/-- The finite-total-time product vanishes precisely at an exact zero factor. -/
lemma mode_product_limit_zero_iff (h : ℕ → ℝ) (lam : ℝ)
    (hs : Summable fun n => ‖h n‖) :
    (∏' k, (1 - lam * h k)) = 0 ↔ ∃ k, lam * h k = 1 := by
  constructor
  · intro hz
    by_contra! hn
    have hs' : Summable fun n => ‖-(lam * h n)‖ := by
      simpa only [norm_neg, norm_mul] using hs.mul_left ‖lam‖
    have hne : ∀ n, 1 + -(lam * h n) ≠ 0 := fun n => by
      intro hh
      apply hn n
      linarith
    exact (tprod_one_add_ne_zero_of_summable hne hs') (by simpa [← sub_eq_add_neg] using hz)
  · rintro ⟨k, hk⟩
    have hp := mode_product_tendsto h lam hs
    have hf : ∀ᶠ n : ℕ in atTop, (∏ j ∈ range n, (1 - lam * h j)) = 0 := by
      refine eventually_atTop.2 ⟨k + 1, fun n hn => ?_⟩
      apply prod_eq_zero (mem_range.2 (Nat.lt_of_succ_le hn))
      rw [hk, sub_self]
    exact tendsto_nhds_unique hp (tendsto_const_nhds.congr' hf.symm)

omit [DecidableEq ι] in
/-- A finite-total-time physical mode disappears exactly if initially absent
or a step has hit its reciprocal eigenvalue. -/
lemma modal_tendsto_zero_iff (v : ι → ℝ) (lam : ℝ)
    (hv : ∀ i, N.generator v i = lam * v i) (h : ℕ → ℝ)
    (hs : Summable fun n => ‖h n‖) (T : ℕ → ι → ℝ)
    (ht : ∀ n i, T (n + 1) i = T n i + h n * (N.inflow (T n) i / N.capacity i)) :
    Tendsto (fun n => N.weightedPair v (T n)) atTop (𝓝 0) ↔
      N.weightedPair v (T 0) = 0 ∨ ∃ k, lam * h k = 1 := by
  have hp : Tendsto (fun n => N.weightedPair v (T n)) atTop
      (𝓝 ((∏' k, (1 - lam * h k)) * N.weightedPair v (T 0))) := by
    simpa only [N.mode_product v lam hv h T ht] using
      (mode_product_tendsto h lam hs).mul_const (N.weightedPair v (T 0))
  constructor
  · intro hz
    have he := tendsto_nhds_unique hp hz
    rcases mul_eq_zero.mp he with he | he
    · exact Or.inr ((mode_product_limit_zero_iff h lam hs).mp he)
    · exact Or.inl he
  · rintro (hz | hz)
    · simpa only [hz, mul_zero] using hp
    · simpa only [(mode_product_limit_zero_iff h lam hs).mpr hz, zero_mul] using hp

end

/-! ## D. Native finite-time elimination example -/

namespace Examples

/-- The connected two-body network reaches equilibrium in one half-unit step,
despite keeping a strictly positive diagonal. -/
lemma coupled_half_step (T : Bool → ℝ) (i : Bool) :
    T i + (1 / 2 : ℝ) * (coupled.inflow T i / coupled.capacity i) =
      coupled.mean T := by
  cases i <;> norm_num [inflow, coupled, mean, heat, Fintype.sum_bool] <;> ring

lemma coupled_half_step_margin (i : Bool) :
    (1 / 2 : ℝ) * coupled.exitRate i ≤ 1 - (1 / 2 : ℝ) := by
  cases i <;> norm_num [coupled, exitRate, eulerRate, Fintype.sum_bool]

end Examples

end Thermodynamics.HeatNetwork
