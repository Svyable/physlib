/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-!

# Nonlinear stability in ideal magnetohydrodynamics

A relative energy estimate for two finite Galerkin solutions in Elsässer variables.

## i. Overview

The two Elsässer fields are velocity plus and minus magnetic field in velocity
units. Each transports the other. In a divergence-free orthonormal basis on a
closed domain, integration by parts makes the advection coefficients skew in
the transported and tested indices. We take this finite tensor as input, with
the sign of the evolution equation absorbed into it.

When two solutions are subtracted, the transport of their difference cancels
from its energy derivative. The two remaining terms combine into a single
matrix determined by the reference solution. Bounding its absolute row and
column sums controls perturbations of arbitrary size on their common interval.
No continuum limit or global solution existence is assumed.

## ii. Key results

- `FluidDynamics.Elsasser.relative_deriv` computes the exact perturbation energy rate.
- `FluidDynamics.Elsasser.stability` gives the finite time comparison estimate.
- `FluidDynamics.Elsasser.unique` needs only common initial data and the equations.

## iii. Table of contents

- A. Skew transport
- B. Perturbation energy
- C. Nonlinear stability

## iv. References

* H. Goedbloed, R. Keppens and S. Poedts, Magnetohydrodynamics of Laboratory
  and Astrophysical Plasmas, for ideal magnetohydrodynamics. [ref: goedbloed_keppens_poedts_2019]
-/

@[expose] public noncomputable section

namespace FluidDynamics.Elsasser

open Finset Set

variable {ι : Type*} [Fintype ι]


/-!

## A. Skew transport

-/

/-- A transport coefficient tensor, ordered by advecting, tested and transported mode. -/
def Skew (T : (ι → ι → ι → ℝ)) : Prop := ∀ k i j, T k i j = -T k j i

/-- Action of each basis advection field on the transported coefficients. -/
def action (T : (ι → ι → ι → ℝ)) (x : (ι → ℝ)) (i k : ι) : ℝ := ∑ j, T k i j * x j

/-- Signed Galerkin transport of `x` by `y`. -/
def transport (T : (ι → ι → ι → ℝ)) (y x : (ι → ℝ)) (i : ι) : ℝ := ∑ k, y k * action T x i k

/-- Ideal incompressible Galerkin equations at a time, with full nonlinear transport. -/
def Evolves (T : (ι → ι → ι → ℝ)) (x y : ℝ → (ι → ℝ)) (t : ℝ) : Prop :=
  (∀ i, HasDerivAt (fun s => x s i) (transport T (y t) (x t) i) t) ∧
  (∀ i, HasDerivAt (fun s => y s i) (transport T (x t) (y t) i) t)

variable {T : (ι → ι → ι → ℝ)}

/-- Transport by any field does zero work on the transported field. -/
lemma no_work (hs : Skew T) (x y : (ι → ℝ)) : ∑ i, x i * transport T y x i = 0 := by
  simp only [transport, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun k _ => ?_
  unfold action
  simp only [mul_sum]
  apply eq_zero_of_neg_eq
  conv_lhs => rw [sum_comm]
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [hs k j i]
  ring

private lemma split_transport (T : (ι → ι → ι → ℝ)) (x y X Y : (ι → ℝ)) (i : ι) :
    transport T y x i - transport T Y X i =
      transport T y (x - X) i + transport T (y - Y) X i := by
  simp only [transport, action, Pi.sub_apply, sub_mul, mul_sub, sum_sub_distrib]
  ring

/-!

## B. Perturbation energy

-/

/-- Sum of squared mode differences with the conventional factor one half. -/
def energy (p q : (ι → ℝ)) : ℝ := (∑ i, (p i * p i + q i * q i)) / 2

/-- The combined coupling to the reference fields. -/
def coupling (T : (ι → ι → ι → ℝ)) (X Y : (ι → ℝ)) (i k : ι) : ℝ :=
  action T X i k + action T Y k i

/-- Work done on a pair of perturbations by a coupling matrix. -/
def work (C : ι → ι → ℝ) (p q : (ι → ℝ)) : ℝ := ∑ i, ∑ k, (p i * q k) * C i k

private lemma work_eq (T : (ι → ι → ι → ℝ)) (X Y p q : (ι → ℝ)) :
    work (coupling T X Y) p q =
      (∑ i, p i * transport T q X i) + ∑ k, q k * transport T p Y k := by
  simp only [work, coupling, transport, mul_add, sum_add_distrib, mul_sum]
  congr 1
  · refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    ring
  · rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    ring

variable {x y X Y : ℝ → (ι → ℝ)}

/-- The rate only involves the reference coupling and the two differences. -/
lemma relative_deriv (hs : Skew T) {t : ℝ} (h : Evolves T x y t) (g : Evolves T X Y t) :
    HasDerivAt (fun s => energy (x s - X s) (y s - Y s))
      (work (coupling T (X t) (Y t)) (x t - X t) (y t - Y t)) t := by
  let p := x t - X t
  let q := y t - Y t
  let A i := transport T (y t) p i + transport T q (X t) i
  let B i := transport T (x t) q i + transport T p (Y t) i
  have hp (i : ι) : HasDerivAt (fun s => (x s - X s) i) (A i) t :=
    ((h.1 i).sub (g.1 i)).congr_deriv (split_transport T _ _ _ _ i)
  have hq (i : ι) : HasDerivAt (fun s => (y s - Y s) i) (B i) t :=
    ((h.2 i).sub (g.2 i)).congr_deriv (split_transport T _ _ _ _ i)
  have hd := HasDerivAt.fun_sum (u := univ)
    (A := fun i s => (x s - X s) i * (x s - X s) i + (y s - Y s) i * (y s - Y s) i)
    (A' := fun i => 2 * (p i * A i + q i * B i)) (fun i _ => by
      refine (((hp i).mul (hp i)).add ((hq i).mul (hq i))).congr_deriv ?_
      unfold p q
      ring)
  refine (hd.div_const 2).congr_deriv ?_
  rw [← mul_sum, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), work_eq]
  simp only [A, B, mul_add, sum_add_distrib, no_work hs, zero_add]
  rfl

/-!

## C. Nonlinear stability

-/

/-- A common bound on absolute row and column sums controls the energy rate. -/
lemma work_le {C : ι → ι → ℝ} {K : ℝ} (p q : (ι → ℝ))
    (hr : ∀ i, ∑ j, |C i j| ≤ K) (hc : ∀ j, ∑ i, |C i j| ≤ K) :
    |work C p q| ≤ K * energy p q := by
  have h (i j : ι) : |p i * q j * C i j| ≤
      |C i j| * (p i * p i / 2) + |C i j| * (q j * q j / 2) := by
    rw [abs_mul, abs_mul]
    have hu := mul_nonneg (abs_nonneg (C i j)) (sq_nonneg (|p i| - |q j|))
    rw [sub_sq, sq_abs, sq_abs] at hu
    linarith only [hu]
  unfold work
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun j _ => h i j))
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun i j => |C i j| * (q j * q j / 2))]
  simp only [← sum_mul]
  refine (add_le_add (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hr i)
    (div_nonneg (mul_self_nonneg (p i)) (by norm_num)))
    (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hc j)
      (div_nonneg (mul_self_nonneg (q j)) (by norm_num)))).trans ?_
  simp only [energy, sum_add_distrib, ← mul_sum, div_eq_mul_inv, ← sum_mul]
  exact le_of_eq (by ring)

/-- Finite-amplitude stability relative to any reference solution with bounded
coupling. Zero coupling gives a time-uniform estimate. -/
lemma stability (hs : Skew T) {a b K : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, Evolves T x y t) (g : ∀ t ∈ Icc a b, Evolves T X Y t)
    (hr : ∀ t ∈ Ico a b, ∀ i, ∑ j, |coupling T (X t) (Y t) i j| ≤ K)
    (hc : ∀ t ∈ Ico a b, ∀ j, ∑ i, |coupling T (X t) (Y t) i j| ≤ K) :
    energy (x b - X b) (y b - Y b) ≤
      energy (x a - X a) (y a - Y a) * Real.exp (K * (b - a)) := by
  let E (t : ℝ) := energy (x t - X t) (y t - Y t)
  let W (t : ℝ) := work (coupling T (X t) (Y t)) (x t - X t) (y t - Y t)
  have hd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt E (W t) t := relative_deriv hs (h t ht) (g t ht)
  have hn (t : ℝ) : ‖E t‖ = E t := by
    rw [Real.norm_eq_abs, abs_of_nonneg]
    exact div_nonneg (sum_nonneg fun i _ =>
      add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (by norm_num)
  have he := norm_le_gronwallBound_of_norm_deriv_right_le (f := E) (f' := W) (K := K)
    (ε := 0) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (hn a).le
    (fun t ht => by
      rw [add_zero, hn, Real.norm_eq_abs]
      exact work_le _ _ (hr t ht) (hc t ht)) b (right_mem_Icc.mpr hab)
  rw [hn, gronwallBound_ε0] at he
  exact he

/-- Every pair of mode errors is controlled by the relative energy. -/
lemma mode_le (p q : ι → ℝ) (i : ι) :
    p i ^ 2 + q i ^ 2 ≤ 2 * energy p q := by
  rw [energy, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), sq, sq]
  exact single_le_sum (f := fun j => p j * p j + q j * q j)
    (fun j _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mem_univ i)

/-- The reference coupling has a finite bound on every compact solution interval. -/
lemma coupling_bound {a b : ℝ} (g : ∀ t ∈ Icc a b, Evolves T X Y t) :
    ∃ K : ℝ, (∀ t ∈ Ico a b, ∀ i, ∑ j, |coupling T (X t) (Y t) i j| ≤ K) ∧
      ∀ t ∈ Ico a b, ∀ j, ∑ i, |coupling T (X t) (Y t) i j| ≤ K := by
  let f (t : ℝ) (i j : ι) := |coupling T (X t) (Y t) i j|
  have hf (i j : ι) : ContinuousOn (fun t => f t i j) (Icc a b) := by
    refine ContinuousOn.abs (ContinuousOn.add ?_ ?_)
    · exact continuousOn_finsetSum _ fun k _ => continuousOn_const.mul
        (fun t ht => ((g t ht).1 k).continuousAt.continuousWithinAt)
    · exact continuousOn_finsetSum _ fun k _ => continuousOn_const.mul
        (fun t ht => ((g t ht).2 k).continuousAt.continuousWithinAt)
  have hc : ContinuousOn (fun t => ∑ i, ∑ j, f t i j) (Icc a b) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => hf i j
  obtain ⟨K, hK⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  have hu (t : ℝ) (ht : t ∈ Ico a b) : ∑ i, ∑ j, f t i j ≤ K :=
    hK ⟨t, Ico_subset_Icc_self ht, rfl⟩
  refine ⟨K, ?_, ?_⟩
  · intro t ht i
    exact le_trans (single_le_sum (f := fun k => ∑ j, f t k j)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)) (hu t ht)
  · intro t ht j
    exact (sum_le_sum fun i _ => single_le_sum (f := f t i)
      (fun _ _ => abs_nonneg _) (mem_univ j)).trans (hu t ht)

/-- Two solutions with the same initial modes coincide at the other endpoint. -/
lemma unique (hs : Skew T) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, Evolves T x y t) (g : ∀ t ∈ Icc a b, Evolves T X Y t)
    (hx : x a = X a) (hy : y a = Y a) : x b = X b ∧ y b = Y b := by
  obtain ⟨K, hr, hc⟩ := coupling_bound g
  have he := stability hs hab h g hr hc
  rw [hx, hy, sub_self, sub_self, show energy (0 : ι → ℝ) 0 = 0 by simp [energy], zero_mul] at he
  have hz (i : ι) : x b i = X b i ∧ y b i = Y b i := by
    have hi := mode_le (x b - X b) (y b - Y b) i
    simp only [Pi.sub_apply] at hi
    constructor <;> nlinarith [sq_nonneg (x b i - X b i), sq_nonneg (y b i - Y b i)]
  exact ⟨funext fun i => (hz i).1, funext fun i => (hz i).2⟩

end FluidDynamics.Elsasser
