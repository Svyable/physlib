/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Observable oscillation in finite consensus

## i. Overview

The right action of a row-stochastic matrix averages real observables.
The maximum pairwise difference contracts by the largest half row distance.
A binary observable separates a maximizing row pair and attains that coefficient.
The same coefficient equals one minus the smallest common row mass.

The result applies to time-dependent discrete consensus matrices, with an optional additive
disturbance. It does not identify those matrices with a continuous heat or phase trajectory.

## ii. Key results

- `oscillation_mulVec_le`: exact-coefficient contraction of observables.
- `exists_binary_attains`: the bound is attained by a binary observable.
- `coefficient_eq_one_sub_overlap`: alternative common-mass formula.
- `trajectory_bound`: recursively accumulated disagreement budget.

## iii. Table of contents

- A. Oscillation and row overlap
- B. Contraction and attainment
- C. Time-dependent updates

## iv. References

- E. Seneta, Coefficients of ergodicity: structure and applications, Adv. Appl. Prob.
  11 (1979), 576–590.
- D. A. Levin and Y. Peres, Markov Chains and Mixing Times, 2nd ed., AMS, 2017.
-/

@[expose] public section

open scoped Matrix BigOperators
open Finset

namespace ClassicalMechanics.Consensus

noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-! ## A. Oscillation and row overlap -/

/-- The maximum pairwise absolute difference of an observable. -/
def oscillation (x : ι → ℝ) : ℝ :=
  (univ : Finset (ι × ι)).sup' univ_nonempty (fun p => |x p.1 - x p.2|)

lemma abs_sub_le_oscillation (x : ι → ℝ) (i j : ι) :
    |x i - x j| ≤ oscillation x :=
  le_sup' (fun p : ι × ι => |x p.1 - x p.2|) (mem_univ (i, j))

lemma oscillation_le (x : ι → ℝ) (r : ℝ) (h : ∀ i j, |x i - x j| ≤ r) :
    oscillation x ≤ r :=
  sup'_le _ _ (fun p _ => h p.1 p.2)

lemma oscillation_nonneg (x : ι → ℝ) : 0 ≤ oscillation x := by
  have i : ι := Classical.choice inferInstance
  exact (abs_nonneg (x i - x i)).trans (abs_sub_le_oscillation x i i)

/-- The half absolute distance of two rows of a matrix. -/
def rowDistance (P : Matrix ι ι ℝ) (i j : ι) : ℝ :=
  (∑ k, |P i k - P j k|) / 2

/-- The sharp finite disagreement coefficient of a row-stochastic matrix. -/
def coefficient (P : Matrix ι ι ℝ) : ℝ :=
  (univ : Finset (ι × ι)).sup' univ_nonempty (fun p => rowDistance P p.1 p.2)

lemma rowDistance_le_coefficient (P : Matrix ι ι ℝ) (i j : ι) :
    rowDistance P i j ≤ coefficient P :=
  le_sup' (fun p : ι × ι => rowDistance P p.1 p.2) (mem_univ (i, j))

lemma coefficient_nonneg (P : Matrix ι ι ℝ) : 0 ≤ coefficient P := by
  have i : ι := Classical.choice inferInstance
  have h : 0 ≤ rowDistance P i i := by simp [rowDistance]
  exact h.trans (rowDistance_le_coefficient P i i)

variable [DecidableEq ι]

/-- Minimum shared mass between two rows. -/
def overlap (P : Matrix ι ι ℝ) : ℝ :=
  (univ : Finset (ι × ι)).inf' univ_nonempty (fun p => ∑ k, min (P p.1 k) (P p.2 k))

omit [Nonempty ι] in
lemma rowDistance_eq_one_sub (P : Matrix ι ι ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ ι) (i j : ι) :
    rowDistance P i j = 1 - ∑ k, min (P i k) (P j k) := by
  have h (k : ι) : |P i k - P j k| =
      P i k + P j k - 2 * min (P i k) (P j k) := by
    rcases le_total (P i k) (P j k) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]
      ring
  simp only [rowDistance, h, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    Matrix.sum_row_of_mem_rowStochastic hP]
  ring

lemma coefficient_eq_one_sub_overlap (P : Matrix ι ι ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ ι) :
    coefficient P = 1 - overlap P := by
  obtain ⟨p, hp, he⟩ := exists_mem_eq_sup' (s := (univ : Finset (ι × ι)))
    univ_nonempty (fun p => rowDistance P p.1 p.2)
  obtain ⟨q, hq, hf⟩ := exists_mem_eq_inf' (s := (univ : Finset (ι × ι)))
    univ_nonempty (fun p => ∑ k, min (P p.1 k) (P p.2 k))
  have h1 : overlap P ≤ ∑ k, min (P p.1 k) (P p.2 k) := inf'_le _ hp
  have h2 : rowDistance P q.1 q.2 ≤ coefficient P :=
    rowDistance_le_coefficient P q.1 q.2
  change coefficient P = rowDistance P p.1 p.2 at he
  change overlap P = ∑ k, min (P q.1 k) (P q.2 k) at hf
  rw [rowDistance_eq_one_sub P hP] at he h2
  linarith only [h1, h2, he, hf]

lemma coefficient_le_one (P : Matrix ι ι ℝ) (hP : P ∈ Matrix.rowStochastic ℝ ι) :
    coefficient P ≤ 1 := by
  apply sup'_le
  intro p _
  rw [rowDistance_eq_one_sub P hP]
  have hn : 0 ≤ ∑ k, min (P p.1 k) (P p.2 k) :=
    sum_nonneg (fun k _ => le_min (hP.1 _ _) (hP.1 _ _))
  linarith

/-! ## B. Contraction and attainment -/

omit [DecidableEq ι] in
/-- Choose the midpoint of the range; every centered value is bounded by half the oscillation. -/
private lemma exists_center (x : ι → ℝ) :
    ∃ c : ℝ, ∀ k, |x k - c| ≤ oscillation x / 2 := by
  let lo := (univ : Finset ι).inf' univ_nonempty x
  let hi := (univ : Finset ι).sup' univ_nonempty x
  obtain ⟨i, hiMem, hiEq⟩ := exists_mem_eq_sup' (s := (univ : Finset ι)) univ_nonempty x
  obtain ⟨j, hjMem, loEq⟩ := exists_mem_eq_inf' (s := (univ : Finset ι)) univ_nonempty x
  have hr : hi - lo ≤ oscillation x := by
    change hi = x i at hiEq
    change lo = x j at loEq
    rw [hiEq, loEq]
    exact (le_abs_self _).trans (abs_sub_le_oscillation x i j)
  refine ⟨(lo + hi) / 2, fun k => ?_⟩
  have hl : lo ≤ x k := inf'_le _ (mem_univ k)
  have hu : x k ≤ hi := le_sup' _ (mem_univ k)
  rw [abs_le]
  constructor <;> linarith only [hl, hu, hr]

/-- Right action on real observables contracts oscillation by the exact row coefficient. -/
lemma oscillation_mulVec_le (P : Matrix ι ι ℝ) (hP : P ∈ Matrix.rowStochastic ℝ ι)
    (x : ι → ℝ) : oscillation (P *ᵥ x) ≤ coefficient P * oscillation x := by
  obtain ⟨c, hc⟩ := exists_center x
  apply oscillation_le
  intro i j
  have he : (P *ᵥ x) i - (P *ᵥ x) j =
      ∑ k, (P i k - P j k) * (x k - c) := by
    simp only [Matrix.mulVec, dotProduct, mul_sub, sum_sub_distrib, sub_mul]
    have hc' : (∑ k, P i k * c) = ∑ k, P j k * c := by
      rw [← sum_mul, ← sum_mul, Matrix.sum_row_of_mem_rowStochastic hP,
        Matrix.sum_row_of_mem_rowStochastic hP]
    linarith only [hc']
  rw [he]
  calc
    _ ≤ ∑ k, |(P i k - P j k) * (x k - c)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, |P i k - P j k| * (oscillation x / 2) := by
      apply sum_le_sum
      intro k _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hc k) (abs_nonneg _)
    _ = rowDistance P i j * oscillation x := by rw [← sum_mul, rowDistance]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (rowDistance_le_coefficient P i j)
      (oscillation_nonneg x)

/-- A binary observable separates a maximizing row pair and attains the coefficient. -/
lemma exists_binary_attains (P : Matrix ι ι ℝ) (hP : P ∈ Matrix.rowStochastic ℝ ι) :
    ∃ x : ι → ℝ, (∀ i, x i = 0 ∨ x i = 1) ∧ oscillation x ≤ 1 ∧
      oscillation (P *ᵥ x) = coefficient P := by
  obtain ⟨p, _, hp⟩ := exists_mem_eq_sup' (s := (univ : Finset (ι × ι)))
    univ_nonempty (fun p => rowDistance P p.1 p.2)
  change coefficient P = rowDistance P p.1 p.2 at hp
  let x : ι → ℝ := fun k => if P p.2 k ≤ P p.1 k then 1 else 0
  have hb (k : ι) : x k = 0 ∨ x k = 1 := by
    unfold x
    split <;> simp
  have hx : oscillation x ≤ 1 := by
    apply oscillation_le
    intro i j
    rcases hb i with h | h <;> rcases hb j with g | g <;> simp [h, g]
  have hterm (k : ι) : (P p.1 k - P p.2 k) * x k =
      ((P p.1 k - P p.2 k) + |P p.1 k - P p.2 k|) / 2 := by
    unfold x
    split
    · rename_i h
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    · rename_i h
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
      ring
  have he : (P *ᵥ x) p.1 - (P *ᵥ x) p.2 = coefficient P := by
    rw [hp, rowDistance]
    calc
      _ = ∑ k, (P p.1 k - P p.2 k) * x k := by
        simp only [Matrix.mulVec, dotProduct, sub_mul, sum_sub_distrib]
      _ = _ := by
        simp_rw [hterm]
        rw [← sum_div, sum_add_distrib, sum_sub_distrib,
          Matrix.sum_row_of_mem_rowStochastic hP, Matrix.sum_row_of_mem_rowStochastic hP,
          sub_self, zero_add]
  refine ⟨x, hb, hx, le_antisymm ?_ ?_⟩
  · calc
      _ ≤ coefficient P * oscillation x := oscillation_mulVec_le P hP x
      _ ≤ coefficient P := by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hx (coefficient_nonneg P)
  · have h := abs_sub_le_oscillation (P *ᵥ x) p.1 p.2
    rw [he, abs_of_nonneg (coefficient_nonneg P)] at h
    exact h

/-! ## C. Time-dependent updates -/

omit [DecidableEq ι] in
lemma oscillation_add_le (x y : ι → ℝ) :
    oscillation (x + y) ≤ oscillation x + oscillation y := by
  apply oscillation_le
  intro i j
  change |x i + y i - (x j + y j)| ≤ _
  rw [show x i + y i - (x j + y j) = (x i - x j) + (y i - y j) by ring]
  exact (abs_add_le _ _).trans (add_le_add (abs_sub_le_oscillation x i j)
    (abs_sub_le_oscillation y i j))

/-- Recursion for a deterministic disagreement budget with additive perturbation. -/
def budget (P : ℕ → Matrix ι ι ℝ) (e : ℕ → ℝ) (initial : ℝ) : ℕ → ℝ
  | 0 => initial
  | n + 1 => coefficient (P n) * budget P e initial n + e n

/-- Every sequence satisfying the actual disturbed averaging equation obeys the budget. -/
lemma trajectory_bound (P : ℕ → Matrix ι ι ℝ)
    (hP : ∀ n, P n ∈ Matrix.rowStochastic ℝ ι) (x w : ℕ → ι → ℝ)
    (e : ℕ → ℝ) (hw : ∀ n, oscillation (w n) ≤ e n)
    (h : ∀ n, x (n + 1) = P n *ᵥ x n + w n) :
    ∀ n, oscillation (x n) ≤ budget P e (oscillation (x 0)) n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [h n, budget]
    exact (oscillation_add_le _ _).trans (add_le_add
      ((oscillation_mulVec_le _ (hP n) _).trans
        (mul_le_mul_of_nonneg_left ih (coefficient_nonneg _))) (hw n))

/-- In the undisturbed case the explicit product of step coefficients bounds disagreement. -/
lemma trajectory_product_bound (P : ℕ → Matrix ι ι ℝ)
    (hP : ∀ n, P n ∈ Matrix.rowStochastic ℝ ι) (x : ℕ → ι → ℝ)
    (h : ∀ n, x (n + 1) = P n *ᵥ x n) :
    ∀ n, oscillation (x n) ≤ (∏ k ∈ range n, coefficient (P k)) * oscillation (x 0) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n, prod_range_succ]
    exact (oscillation_mulVec_le _ (hP n) _).trans (by
      calc
        _ ≤ coefficient (P n) * ((∏ k ∈ range n, coefficient (P k)) *
            oscillation (x 0)) := mul_le_mul_of_nonneg_left ih (coefficient_nonneg _)
        _ = _ := by ring)

/-- The identity on two nodes gives the sharp no-contraction boundary. -/
lemma identity_two_coefficient : coefficient (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  have hP : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.rowStochastic ℝ (Fin 2) :=
    (Matrix.rowStochastic ℝ (Fin 2)).one_mem
  apply le_antisymm (coefficient_le_one _ hP)
  have h := rowDistance_le_coefficient (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  norm_num [rowDistance, Fin.sum_univ_two, Matrix.one_apply] at h
  exact h

/-- At coefficient one the identity trajectory can preserve disagreement forever. -/
lemma identity_two_no_consensus :
    ∃ x : Fin 2 → ℝ, oscillation x = 1 ∧
      ∀ n : ℕ, oscillation ((1 : Matrix (Fin 2) (Fin 2) ℝ) ^ n *ᵥ x) = 1 := by
  let x : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1
  have hx : oscillation x = 1 := by
    apply le_antisymm
    · apply oscillation_le
      intro i j
      fin_cases i <;> fin_cases j <;> norm_num [x]
    · have h := abs_sub_le_oscillation x 0 1
      norm_num [x] at h
      exact h
  exact ⟨x, hx, fun n => by simpa using hx⟩

end
end ClassicalMechanics.Consensus
