/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.FluidDynamics.NonlinearEnergy
import Mathlib.Tactic.Linarith

/-!

# Compactness and stability of Elsasser mode errors

A dimension independent relative energy estimate passes to countably many modes.

## i. Overview

Consider pairs of nonlinear Galerkin solutions with a common bound on reference
couplings and initial relative energy. At each fixed terminal time we extract a
common subsequence for both signed errors. Every such coordinate limit has finite
energy with the same stability constant. The proof uses finite subsums, allowing
energy to escape to high modes. It does not pass the nonlinear equation to the
limit or assert convergence of the full trajectories.

## ii. Key results

- `FluidDynamics.Elsasser.limit_energy` controls all coordinate limits.
- `FluidDynamics.Elsasser.galerkin_limit` constructs a subsequence from the dynamics.

## iii. Table of contents

- A. Countable mode energy
- B. Compactness for nonlinear solutions

## iv. References

* H. Goedbloed, R. Keppens and S. Poedts, Magnetohydrodynamics of Laboratory
  and Astrophysical Plasmas, for ideal magnetohydrodynamics. [ref: goedbloed_keppens_poedts_2019]
-/

@[expose] public noncomputable section

namespace FluidDynamics.Elsasser

open Finset Set Filter
open scoped Topology

/-!

## A. Countable mode energy

-/

/-- Zero extension of a truncation. -/
def pad {n : ℕ} (p : Fin n → ℝ) (i : ℕ) : ℝ := if h : i < n then p ⟨i, h⟩ else 0

/-- Joint energy density in a single mode. -/
def density (p q : ℕ → ℝ) (i : ℕ) : ℝ := (p i * p i + q i * q i) / 2

private lemma nonneg (p q : ℕ → ℝ) : 0 ≤ density p q :=
  fun _ => div_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (by norm_num)

private lemma partial_le {n : ℕ} (p q : Fin n → ℝ) (s : Finset ℕ) :
    ∑ i ∈ s, density (pad p) (pad q) i ≤ energy p q := by
  let f := density (pad p) (pad q)
  calc
    _ = ∑ i ∈ s ∩ range n, f i := by
      symm
      apply sum_subset inter_subset_left
      intro i hi hn
      have hu : ¬i < n := fun h => hn (Finset.mem_inter.mpr ⟨hi, mem_range.mpr h⟩)
      simp [f, density, pad, hu]
    _ ≤ ∑ i ∈ range n, f i :=
      sum_le_sum_of_subset_of_nonneg inter_subset_right fun i _ _ => nonneg _ _ i
    _ = energy p q := by
      rw [← Fin.sum_univ_eq_sum_range]
      simp [f, density, pad, energy, div_eq_mul_inv, sum_mul]

/-- Every coordinate limit inherits the energy bound, with summability proved
before using the infinite sum. The energy budgets may converge from above. -/
lemma limit_energy {N : ℕ → ℕ} (p q : (n : ℕ) → Fin (N n) → ℝ)
    {u v : ℕ → ℝ} {C : ℕ → ℝ} {L : ℝ}
    (hp : Tendsto (fun n => pad (p n)) atTop (𝓝 u))
    (hq : Tendsto (fun n => pad (q n)) atTop (𝓝 v))
    (hc : Tendsto C atTop (𝓝 L)) (he : ∀ n, energy (p n) (q n) ≤ C n) :
    Summable (density u v) ∧ ∑' i, density u v i ≤ L := by
  have bound (s : Finset ℕ) : ∑ i ∈ s, density u v i ≤ L := by
    have ht (i : ℕ) : Tendsto (fun n => density (pad (p n)) (pad (q n)) i)
        atTop (𝓝 (density u v i)) := by
      have h := tendsto_pi_nhds.mp hp i
      have g := tendsto_pi_nhds.mp hq i
      exact ((h.mul h).add (g.mul g)).div_const _
    exact le_of_tendsto_of_tendsto (tendsto_finsetSum s (fun i _ => ht i)) hc
      (Eventually.of_forall fun n => (partial_le (p n) (q n) s).trans (he n))
  exact ⟨summable_of_sum_le (nonneg u v) bound, Real.tsum_le_of_sum_le (nonneg u v) bound⟩

/-!

## B. Compactness for nonlinear solutions

-/

private lemma compact_errors (p q : (n : ℕ) → Fin n → ℝ) {C : ℝ}
    (he : ∀ n, energy (p n) (q n) ≤ C) :
    ∃ (φ : ℕ → ℕ) (u v : ℕ → ℝ), StrictMono φ ∧
      Tendsto (fun n => pad (p (φ n))) atTop (𝓝 u) ∧
      Tendsto (fun n => pad (q (φ n))) atTop (𝓝 v) := by
  let R := Real.sqrt (2 * C)
  let box : Set (ℕ → ℝ) := Icc (fun _ => -R) (fun _ => R)
  have hb (n : ℕ) : (pad (p n), pad (q n)) ∈ box ×ˢ box := by
    have ha (i : ℕ) : |pad (p n) i| ≤ R ∧ |pad (q n) i| ≤ R := by
      by_cases hi : i < n
      · have h := (mode_le (p n) (q n) ⟨i, hi⟩).trans
          (mul_le_mul_of_nonneg_left (he n) (by norm_num))
        simp only [pad, dite_eq_left hi]
        constructor <;> apply Real.le_sqrt_of_sq_le <;> rw [sq_abs] <;>
          nlinarith [sq_nonneg (p n ⟨i, hi⟩), sq_nonneg (q n ⟨i, hi⟩)]
      · simp [pad, hi, R, Real.sqrt_nonneg]
    exact ⟨⟨fun i => (abs_le.mp (ha i).1).1, fun i => (abs_le.mp (ha i).1).2⟩,
      ⟨fun i => (abs_le.mp (ha i).2).1, fun i => (abs_le.mp (ha i).2).2⟩⟩
  have hc : IsCompact box := isCompact_Icc
  obtain ⟨z, _, φ, hφ, ht⟩ := (hc.prod hc).tendsto_subseq
    (x := fun n => (pad (p n), pad (q n))) hb
  exact ⟨φ, z.1, z.2, hφ, continuous_fst.continuousAt.tendsto.comp ht,
    continuous_snd.continuousAt.tendsto.comp ht⟩

/-- At every fixed time a subsequence of the nonlinear errors converges mode by
mode. The infinite limit obeys the same exponential bound as each truncation. -/
lemma galerkin_limit {a b K E : ℝ} (hab : a ≤ b)
    (T : (n : ℕ) → Fin n → Fin n → Fin n → ℝ) (hs : ∀ n, Skew (T n))
    (x y X Y : (n : ℕ) → ℝ → Fin n → ℝ)
    (h : ∀ n, ∀ t ∈ Icc a b, Evolves (T n) (x n) (y n) t)
    (g : ∀ n, ∀ t ∈ Icc a b, Evolves (T n) (X n) (Y n) t)
    (hr : ∀ n, ∀ t ∈ Ico a b, ∀ i, ∑ j, |coupling (T n) (X n t) (Y n t) i j| ≤ K)
    (hc : ∀ n, ∀ t ∈ Ico a b, ∀ j, ∑ i, |coupling (T n) (X n t) (Y n t) i j| ≤ K)
    (he : ∀ n, energy (x n a - X n a) (y n a - Y n a) ≤ E) :
    ∃ (φ : ℕ → ℕ) (u v : ℕ → ℝ), StrictMono φ ∧
      Tendsto (fun n => pad (x (φ n) b - X (φ n) b)) atTop (𝓝 u) ∧
      Tendsto (fun n => pad (y (φ n) b - Y (φ n) b)) atTop (𝓝 v) ∧
      Summable (density u v) ∧ ∑' i, density u v i ≤ E * Real.exp (K * (b - a)) := by
  let p (n : ℕ) := x n b - X n b
  let q (n : ℕ) := y n b - Y n b
  have bound (n : ℕ) : energy (p n) (q n) ≤ E * Real.exp (K * (b - a)) :=
    (stability (hs n) hab (h n) (g n) (hr n) (hc n)).trans
      (mul_le_mul_of_nonneg_right (he n) (Real.exp_pos _).le)
  obtain ⟨φ, u, v, hφ, hp, hq⟩ := compact_errors p q bound
  exact ⟨φ, u, v, hφ, hp, hq, limit_energy (N := φ) (fun n => p (φ n))
    (fun n => q (φ n)) hp hq tendsto_const_nhds (fun n => bound (φ n))⟩

end FluidDynamics.Elsasser
