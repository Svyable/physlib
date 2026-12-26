/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.Thermodynamics.HeatNetwork.EulerConsensus
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Connected discrete heat convergence

## i. Overview

A positive fixed Euler increment and strictly positive diagonal make every conducting
edge a positive matrix entry. In a connected finite network, paths give positive entries
of suitable matrix powers, and positive diagonal entries allow shorter paths to be padded.
Thus some common positive power has strictly positive entries and a disagreement coefficient
strictly below one.

The exact blockwise oscillation estimate, together with conservation of capacity-weighted
heat, proves convergence of every discrete temperature trajectory to the initial weighted
mean. This includes singleton networks. No convergence of the Euler method to a continuous
differential equation is asserted.

## ii. Key results

- `exists_euler_positive_block`: connected heat network supplies a positive power.
- `exists_euler_contracting_block`: its coefficient is strictly less than one.
- `euler_block_error`: geometric blockwise error bound about the conserved mean.
- `euler_trajectory_tendsto_mean`: convergence of the actual fixed-step recurrence.

## iii. Table of contents

- A. Positive powers and connected heat kernels
- B. Conserved mean and blockwise error
- C. Convergence of actual discrete trajectories

## iv. References

- Native insulated heat balance and exact Euler update in
  `Physlib.Thermodynamics.HeatNetwork.EulerConsensus`.
- Dobrushin observable contraction in `Physlib.ClassicalMechanics.Consensus`.
-/

@[expose] public section

open scoped Matrix BigOperators
open Finset Filter Topology
open ClassicalMechanics.Consensus

namespace Thermodynamics.HeatNetwork

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (N : HeatNetwork ι)

/-! ## A. Positive powers and connected heat kernels -/

omit [Nonempty ι] in
private lemma entry_mul_pos (P Q : Matrix ι ι ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ ι) (hQ : Q ∈ Matrix.rowStochastic ℝ ι)
    (i j k : ι) (hi : 0 < P i k) (hj : 0 < Q k j) :
    0 < (P * Q) i j := by
  rw [Matrix.mul_apply]
  exact (mul_pos hi hj).trans_le
    (single_le_sum (fun l _ => mul_nonneg (hP.1 i l) (hQ.1 l j)) (mem_univ k))

omit [Nonempty ι] in
private lemma pow_entry_pos_of_path (P : Matrix ι ι ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ ι) {i j : ι}
    (hp : Relation.ReflTransGen (fun a b => 0 < P a b) i j) :
    ∃ n : ℕ, 0 < (P ^ n) i j := by
  induction hp with
  | refl => exact ⟨0, by simp⟩
  | @tail k l _ hkl ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, ?_⟩
    rw [pow_succ]
    exact entry_mul_pos _ _ ((Matrix.rowStochastic ℝ ι).pow_mem hP n) hP i l k hn hkl

omit [Nonempty ι] in
private lemma pow_entry_pos_pad (P : Matrix ι ι ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ ι) (hd : ∀ i, 0 < P i i)
    (i j : ι) {n m : ℕ} (hn : 0 < (P ^ n) i j) (hnm : n ≤ m) :
    0 < (P ^ m) i j := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hnm
  clear hnm
  induction a with
  | zero => simpa using hn
  | succ a ih =>
    rw [Nat.add_succ, pow_succ]
    exact entry_mul_pos _ _ ((Matrix.rowStochastic ℝ ι).pow_mem hP (n + a))
      hP i j j ih (hd j)

omit [Nonempty ι] in
/-- A conducting edge of the actual Euler matrix is positive when the increment is positive
and the diagonal is strictly positive. -/
lemma euler_edge_pos (h : ℝ) (hh : 0 < h) (hc : ∀ i, h * N.exitRate i < 1)
    (i j : ι) (hij : 0 < N.conductance i j) : 0 < N.eulerKernel h i j := by
  by_cases he : j = i
  · subst j
    exact N.eulerKernel_diag_pos h hc i
  · rw [N.eulerKernel_offdiag h he]
    exact mul_pos hh (div_pos hij (N.capacity_pos i))

omit [Nonempty ι] in
/-- Every conducting path yields a positive entry of some power of the Euler kernel. -/
lemma exists_euler_positive_power (h : ℝ) (hh : 0 < h)
    (hc : ∀ i, h * N.exitRate i < 1) {i j : ι}
    (hp : Relation.ReflTransGen (fun a b => 0 < N.conductance a b) i j) :
    ∃ n : ℕ, 0 < ((N.eulerKernel h) ^ n) i j := by
  have hP := N.eulerKernel_mem_rowStochastic h ⟨hh.le, fun i => (hc i).le⟩
  apply pow_entry_pos_of_path _ hP
  induction hp with
  | refl => exact .refl
  | @tail k l _ hkl ih =>
    exact ih.tail (N.euler_edge_pos h hh hc k l hkl)

omit [Nonempty ι] in
/-- Connectivity and a strictly positive diagonal give a common positive matrix power.
The chosen exponent is finite; it is not asserted to be a least diameter. -/
lemma exists_euler_positive_block (h : ℝ) (hh : 0 < h)
    (hc : ∀ i, h * N.exitRate i < 1) (hconn : N.Connected) :
    ∃ B : ℕ, 0 < B ∧ ∀ i j, 0 < ((N.eulerKernel h) ^ B) i j := by
  let P := N.eulerKernel h
  have hP : P ∈ Matrix.rowStochastic ℝ ι :=
    N.eulerKernel_mem_rowStochastic h ⟨hh.le, fun i => (hc i).le⟩
  choose n hn using fun i j => N.exists_euler_positive_power h hh hc (hconn i j)
  let B := 1 + ∑ i, ∑ j, n i j
  refine ⟨B, by unfold B; omega, ?_⟩
  intro i j
  have h1 : n i j ≤ ∑ k, n i k := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
  have h2 : (∑ k, n i k) ≤ ∑ l, ∑ k, n l k :=
    single_le_sum (fun l _ => Nat.zero_le (∑ k, n l k)) (mem_univ i)
  have hnB : n i j ≤ B := by
    unfold B
    omega
  exact pow_entry_pos_pad P hP (N.eulerKernel_diag_pos h hc) i j (hn i j) hnB

private lemma coefficient_lt_one_of_pos (P : Matrix ι ι ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ ι) (hp : ∀ i j, 0 < P i j) :
    coefficient P < 1 := by
  obtain ⟨p, _, he⟩ := exists_mem_eq_inf' (s := (univ : Finset (ι × ι)))
    univ_nonempty (fun p => ∑ k, min (P p.1 k) (P p.2 k))
  have hpos : 0 < ∑ k, min (P p.1 k) (P p.2 k) :=
    sum_pos (fun k _ => lt_min (hp _ _) (hp _ _)) univ_nonempty
  change overlap P = ∑ k, min (P p.1 k) (P p.2 k) at he
  rw [coefficient_eq_one_sub_overlap P hP, he]
  linarith

/-- The common positive power is an actual stochastic block with strict contraction. -/
lemma exists_euler_contracting_block (h : ℝ) (hh : 0 < h)
    (hc : ∀ i, h * N.exitRate i < 1) (hconn : N.Connected) :
    ∃ B : ℕ, 0 < B ∧ coefficient ((N.eulerKernel h) ^ B) < 1 := by
  obtain ⟨B, hB, hp⟩ := N.exists_euler_positive_block h hh hc hconn
  have hP := N.eulerKernel_mem_rowStochastic h ⟨hh.le, fun i => (hc i).le⟩
  exact ⟨B, hB, coefficient_lt_one_of_pos _ ((Matrix.rowStochastic ℝ ι).pow_mem hP B) hp⟩

/-! ## B. Conserved mean and blockwise error -/

omit [DecidableEq ι] in
/-- Every temperature is within the oscillation of the capacity-weighted mean. -/
lemma abs_sub_mean_le_oscillation (T : ι → ℝ) (i : ι) :
    |T i - N.mean T| ≤ oscillation T := by
  have hC := N.sum_capacity_pos
  have hu (j : ι) : T j ≤ T i + oscillation T := by
    have h := (le_abs_self (T j - T i)).trans (abs_sub_le_oscillation T j i)
    linarith only [h]
  have hl (j : ι) : T i - oscillation T ≤ T j := by
    have h := (le_abs_self (T i - T j)).trans (abs_sub_le_oscillation T i j)
    linarith only [h]
  have hupper : N.mean T ≤ T i + oscillation T := by
    unfold mean
    apply (div_le_iff₀ hC).mpr
    calc
      N.heat T = ∑ j, N.capacity j * T j := rfl
      _ ≤ ∑ j, N.capacity j * (T i + oscillation T) :=
        sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hu j) (N.capacity_pos j).le)
      _ = _ := by rw [← sum_mul, mul_comm]
  have hlower : T i - oscillation T ≤ N.mean T := by
    unfold mean
    apply (le_div_iff₀ hC).mpr
    calc
      _ = ∑ j, N.capacity j * (T i - oscillation T) := by rw [← sum_mul, mul_comm]
      _ ≤ ∑ j, N.capacity j * T j :=
        sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hl j) (N.capacity_pos j).le)
      _ = N.heat T := rfl
  rw [abs_le]
  constructor <;> linarith only [hupper, hlower]

omit [Nonempty ι] in
/-- Every power of the actual Euler matrix conserves heat. -/
lemma heat_euler_pow (h : ℝ) (T : ι → ℝ) (n : ℕ) :
    N.heat ((N.eulerKernel h) ^ n *ᵥ T) = N.heat T := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec, N.heat_eulerKernel, ih]

omit [Nonempty ι] in
/-- The exact weighted mean is the same at every step. -/
lemma mean_euler_pow (h : ℝ) (T : ι → ℝ) (n : ℕ) :
    N.mean ((N.eulerKernel h) ^ n *ᵥ T) = N.mean T := by
  unfold mean
  rw [N.heat_euler_pow]

private lemma oscillation_pow_bound (P : Matrix ι ι ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ ι) (T : ι → ℝ) (n : ℕ) :
    oscillation (P ^ n *ᵥ T) ≤ (coefficient P) ^ n * oscillation T := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ']
    exact (oscillation_mulVec_le P hP _).trans (by
      calc
        _ ≤ coefficient P * (coefficient P ^ n * oscillation T) :=
          mul_le_mul_of_nonneg_left ih (coefficient_nonneg P)
        _ = _ := by ring)

private lemma oscillation_pow_mono (P : Matrix ι ι ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ ι) (T : ι → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    oscillation (P ^ n *ᵥ T) ≤ oscillation (P ^ m *ᵥ T) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [Nat.add_comm m d, pow_add, ← Matrix.mulVec_mulVec]
  have hd := (Matrix.rowStochastic ℝ ι).pow_mem hP d
  exact (oscillation_mulVec_le _ hd _).trans (by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (coefficient_le_one _ hd) (oscillation_nonneg _))

/-- The exact blockwise error about the conserved weighted mean, also at all later times. -/
lemma euler_block_error (h : ℝ) (hc : N.EulerCFL h) (T : ι → ℝ)
    (B m n : ℕ) (hn : B * m ≤ n) (i : ι) :
    |((N.eulerKernel h) ^ n *ᵥ T) i - N.mean T| ≤
      coefficient ((N.eulerKernel h) ^ B) ^ m * oscillation T := by
  let P := N.eulerKernel h
  have hP : P ∈ Matrix.rowStochastic ℝ ι := N.eulerKernel_mem_rowStochastic h hc
  calc
    _ ≤ oscillation (P ^ n *ᵥ T) := by
      change |(P ^ n *ᵥ T) i - N.mean T| ≤ _
      rw [← N.mean_euler_pow h T n]
      exact N.abs_sub_mean_le_oscillation _ i
    _ ≤ oscillation (P ^ (B * m) *ᵥ T) := oscillation_pow_mono P hP T hn
    _ ≤ _ := by
      rw [pow_mul]
      exact oscillation_pow_bound _ ((Matrix.rowStochastic ℝ ι).pow_mem hP B) T m

/-! ## C. Convergence of actual discrete trajectories -/

/-- For connected insulated heat networks, all iterates of a strict positive Euler step
converge pointwise to the initial capacity-weighted mean. -/
lemma euler_pow_tendsto_mean (h : ℝ) (hh : 0 < h) (hc : ∀ i, h * N.exitRate i < 1)
    (hconn : N.Connected) (T : ι → ℝ) (i : ι) :
    Tendsto (fun n : ℕ => ((N.eulerKernel h) ^ n *ᵥ T) i) atTop (𝓝 (N.mean T)) := by
  obtain ⟨B, _, hδ⟩ := N.exists_euler_contracting_block h hh hc hconn
  let δ := coefficient ((N.eulerKernel h) ^ B)
  have hd0 : 0 ≤ δ := coefficient_nonneg _
  have hlim : Tendsto (fun m : ℕ => δ ^ m * oscillation T) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hd0 hδ).mul_const (oscillation T)
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.1 hlim ε hε
  have hsmall : δ ^ m * oscillation T < ε := by
    have hb := hm m le_rfl
    rw [Real.dist_0_eq_abs] at hb
    exact (le_abs_self _).trans_lt hb
  refine ⟨B * m, fun n hn => ?_⟩
  rw [Real.dist_eq]
  exact (N.euler_block_error h ⟨hh.le, fun i => (hc i).le⟩ T B m n hn i).trans_lt hsmall

omit [Nonempty ι] in
/-- An actual fixed-step physical-coordinate recurrence is the corresponding matrix power. -/
lemma euler_trajectory_eq_pow (h : ℝ) (T : ℕ → ι → ℝ)
    (ht : ∀ n i, T (n + 1) i = T n i + h * (N.inflow (T n) i / N.capacity i)) :
    ∀ n, T n = (N.eulerKernel h) ^ n *ᵥ T 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ← ih]
    funext i
    rw [ht, N.eulerKernel_mulVec]

/-- Convergence of every actual fixed-step Euler heat trajectory under the connected
strict positivity conditions, with explicitly identified conserved mean. -/
lemma euler_trajectory_tendsto_mean (h : ℝ) (hh : 0 < h)
    (hc : ∀ i, h * N.exitRate i < 1) (hconn : N.Connected) (T : ℕ → ι → ℝ)
    (ht : ∀ n i, T (n + 1) i = T n i + h * (N.inflow (T n) i / N.capacity i)) (i : ι) :
    Tendsto (fun n : ℕ => T n i) atTop (𝓝 (N.mean (T 0))) := by
  have he : (fun n => T n i) = fun n => ((N.eulerKernel h) ^ n *ᵥ T 0) i :=
    funext (fun n => congrFun (N.euler_trajectory_eq_pow h T ht n) i)
  rw [he]
  exact N.euler_pow_tendsto_mean h hh hc hconn (T 0) i

omit [Nonempty ι] in
/-- On a singleton network the Euler update is exactly the identity, for any increment. -/
lemma eulerKernel_eq_one_of_subsingleton [Subsingleton ι] (h : ℝ) :
    N.eulerKernel h = 1 :=
  N.eulerKernel_eq_one_of_isolated h (fun _ _ hj => False.elim (hj (Subsingleton.elim _ _)))

omit [DecidableEq ι] in
/-- The singleton's weighted mean is exactly its initial temperature. -/
lemma mean_eq_of_subsingleton [Subsingleton ι] (T : ι → ℝ) (i : ι) :
    N.mean T = T i := by
  have ho : oscillation T ≤ 0 := oscillation_le _ _ (fun j k => by
    rw [Subsingleton.elim j k, sub_self, abs_zero])
  have hz : |T i - N.mean T| = 0 :=
    le_antisymm ((N.abs_sub_mean_le_oscillation T i).trans ho) (abs_nonneg _)
  exact (sub_eq_zero.mp (abs_eq_zero.mp hz)).symm

end

end Thermodynamics.HeatNetwork
