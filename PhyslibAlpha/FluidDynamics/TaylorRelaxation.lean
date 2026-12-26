/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!

# Helicity realizability and Taylor relaxation

A signed spectral bound distinguishes minimum energy fields from stationary fields.

## i. Overview

Use an orthonormal basis of nonzero curl modes for a closed magnetic system.
The coefficient λ is a signed extremal curl eigenvalue, with λ divided by every
eigenvalue at most one. The relaxation considered here is a helicity preserving
projection of resistive decay. Its multiplier is the energy weighted mean curl.
This is a finite spectral model and does not assume turbulent mixing.

## ii. Key results

- `FluidDynamics.Taylor.minimum` compares a pure curl field with every competitor.
- `FluidDynamics.Taylor.rates` proves helicity conservation and the exact energy rate.
- `FluidDynamics.Taylor.stationary` characterizes zero dissipation.
- `FluidDynamics.Taylor.relaxation` bounds the energy excess on a separated branch.

## iii. Table of contents

- A. Spectral minimum
- B. Constrained relaxation

## iv. References

* H. Goedbloed, R. Keppens and S. Poedts, Magnetohydrodynamics of Laboratory and
  Astrophysical Plasmas. [ref: goedbloed_keppens_poedts_2019]
-/

@[expose] public noncomputable section

namespace FluidDynamics.Taylor

open Finset Set

variable {ι : Type*} [Fintype ι]

/-!

## A. Spectral minimum

-/

/-- Magnetic energy. -/
def energy (B : ι → ℝ) : ℝ := ∑ i, B i * B i / 2

/-- Magnetic helicity in the curl basis. -/
def helicity (ω B : ι → ℝ) : ℝ := ∑ i, B i * B i / ω i

/-- All occupied modes have curl eigenvalue k. -/
def Pure (ω B : ι → ℝ) (k : ℝ) : Prop := ∀ i, B i = 0 ∨ ω i = k

variable {ω : ι → ℝ} {k : ℝ}

private lemma gap (B : ι → ℝ) :
    2 * energy B - k * helicity ω B = ∑ i, (1 - k / ω i) * B i ^ 2 := by
  simp only [energy, helicity, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- The signed realizability bound. Taking both signs gives the absolute bound. -/
lemma realizability (hk : ∀ i, k / ω i ≤ 1) (B : ι → ℝ) :
    k * helicity ω B ≤ 2 * energy B := by
  rw [← sub_nonneg, gap]
  exact sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hk i)) (sq_nonneg _)

/-- Only modes at the extremal eigenvalue may carry energy at equality. -/
lemma equality (hn : ∀ i, ω i ≠ 0) (hk : ∀ i, k / ω i ≤ 1) (B : ι → ℝ) :
    2 * energy B = k * helicity ω B ↔ Pure ω B k := by
  rw [← sub_eq_zero, gap, sum_eq_zero_iff_of_nonneg (fun i _ =>
    mul_nonneg (sub_nonneg.mpr (hk i)) (sq_nonneg _))]
  simp only [Finset.mem_univ, forall_const, mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ)),
    div_eq_one_iff_eq (hn _), sq_eq_zero_iff, Pure]
  exact forall_congr' fun i => by rw [eq_comm (a := k), or_comm]

/-- A pure extremal field globally minimizes energy at its helicity, with all ties. -/
lemma minimum (hn : ∀ i, ω i ≠ 0) (hk : ∀ i, k / ω i ≤ 1)
    {A B : ι → ℝ} (ha : Pure ω A k) (he : helicity ω B = helicity ω A) :
    energy A ≤ energy B ∧ (energy A = energy B ↔ Pure ω B k) := by
  have h := (equality hn hk A).mpr ha
  rw [← equality hn hk B, he]
  have hu := realizability hk B
  rw [he] at hu
  exact ⟨by linarith, by constructor <;> intro <;> linarith⟩

/-!

## B. Constrained relaxation

-/

/-- Positive quadratic cost for a departure from the selected curl eigenvalue. -/
def loss (ω B : ι → ℝ) (r : ℝ) : ℝ := ∑ i, ((ω i - r) * B i) ^ 2

/-- Relaxation fixes precisely the pure states, including higher curl eigenmodes. -/
lemma stationary (ω B : ι → ℝ) (r : ℝ) : loss ω B r = 0 ↔ Pure ω B r := by
  rw [loss, sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
  simp only [Finset.mem_univ, forall_const, sq_eq_zero_iff, mul_eq_zero, sub_eq_zero, Pure]
  exact forall_congr' fun i => or_comm

/-- The energy weighted multiplier cancels the helicity rate and leaves exactly
the curl variance as the negative energy rate. -/
lemma rates (hn : ∀ i, ω i ≠ 0) {B : ℝ → ι → ℝ} {t r : ℝ}
    (hr : ∑ i, (ω i - r) * B t i ^ 2 = 0)
    (h : ∀ i, HasDerivAt (fun s => B s i) (-ω i * (ω i - r) * B t i) t) :
    HasDerivAt (fun s => helicity ω (B s)) 0 t ∧
    HasDerivAt (fun s => energy (B s)) (-loss ω (B t) r) t := by
  constructor
  · have hd := HasDerivAt.fun_sum (u := univ)
      (A := fun i s => B s i * B s i / ω i)
      (A' := fun i => -2 * ((ω i - r) * B t i ^ 2)) (fun i _ => by
        refine (((h i).mul (h i)).div_const _).congr_deriv ?_
        have := hn i
        field_simp
        ring)
    rw [← mul_sum, hr, mul_zero] at hd
    exact hd
  · have hd := HasDerivAt.fun_sum (u := univ)
      (A := fun i s => B s i * B s i / 2)
      (A' := fun i => -(((ω i - r) * B t i) ^ 2) - r * ((ω i - r) * B t i ^ 2))
      (fun i _ => by
        refine (((h i).mul (h i)).div_const _).congr_deriv ?_
        ring)
    rw [sum_sub_distrib, sum_neg_distrib, ← mul_sum, hr, mul_zero, sub_zero] at hd
    exact hd

private lemma coercive {r δ : ℝ} (hp : 0 < k)
    (hs : ∀ i, ω i = k ∨ k + 2 * δ ≤ ω i) (hd : 0 < δ) (hr : r ≤ k + δ) (B : ι → ℝ) :
    δ ^ 2 * (2 * energy B - k * helicity ω B) ≤ loss ω B r := by
  rw [gap, mul_sum, loss]
  refine sum_le_sum fun i _ => ?_
  rcases hs i with he | he
  · rw [he, div_self hp.ne', sub_self, zero_mul, mul_zero]
    exact sq_nonneg _
  have hi : 0 < ω i := by linarith
  have hu : δ ^ 2 ≤ (ω i - r) ^ 2 :=
    pow_le_pow_left₀ hd.le (by linarith) _
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (div_nonneg hp.le hi.le))).trans hu)
    (sq_nonneg _)

/-- Exponential relaxation of excess energy on a positive spectral branch.
The multiplier must remain at least δ below the next spectral band. -/
lemma relaxation {a b δ : ℝ} (hab : a ≤ b) (hp : 0 < k) (hd : 0 < δ)
    (hs : ∀ i, ω i = k ∨ k + 2 * δ ≤ ω i)
    {B : ℝ → ι → ℝ} {r : ℝ → ℝ}
    (hr : ∀ t ∈ Icc a b, r t ≤ k + δ)
    (hc : ∀ t ∈ Icc a b, ∑ i, (ω i - r t) * B t i ^ 2 = 0)
    (h : ∀ t ∈ Icc a b, ∀ i, HasDerivAt (fun s => B s i)
      (-ω i * (ω i - r t) * B t i) t) :
    (2 * energy (B b) - k * helicity ω (B b)) * Real.exp (2 * δ ^ 2 * (b - a)) ≤
      2 * energy (B a) - k * helicity ω (B a) := by
  let E (t : ℝ) := 2 * energy (B t) - k * helicity ω (B t)
  let F (t : ℝ) := E t * Real.exp (2 * δ ^ 2 * (t - a))
  have hn (i : ι) : ω i ≠ 0 := by rcases hs i with h₁ | h₁ <;> linarith
  have hf (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt F (deriv F t) t ∧ deriv F t ≤ 0 := by
    obtain ⟨hh, he⟩ := rates hn (hc t ht) (h t ht)
    have hu : HasDerivAt E (-2 * loss ω (B t) (r t)) t :=
      ((he.const_mul 2).sub (hh.const_mul k)).congr_deriv (by ring)
    have hv : HasDerivAt F _ t :=
      hu.mul ((((hasDerivAt_id' t).sub_const a).const_mul (2 * δ ^ 2)).exp)
    have hw : δ ^ 2 * E t ≤ loss ω (B t) (r t) := coercive hp hs hd (hr t ht) _
    rw [hv.deriv]
    refine ⟨hv, ?_⟩
    linarith only [mul_le_mul_of_nonneg_right hw (Real.exp_pos (2 * δ ^ 2 * (t - a))).le]
  have he : F b ≤ F a := by
    apply antitoneOn_of_deriv_nonpos (f := F) (convex_Icc a b)
      (fun t ht => (hf t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => (hf t (interior_subset ht)).1.differentiableAt.differentiableWithinAt)
      (fun t ht => (hf t (interior_subset ht)).2)
      (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  simpa [F, E] using he

end FluidDynamics.Taylor
