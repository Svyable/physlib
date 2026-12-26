/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.StatisticalMechanics.ReversibleFlow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FieldSimp

/-!

# Spectral gap and reversible relaxation

A Poincaré inequality controls the entire trajectory of a finite reversible flow.

## i. Overview

For normalized reference weights, the centered density ratio has mean zero.
Its weighted square is the Pearson chi-squared divergence. The spectral gap
is supplied as a static lower bound on the Dirichlet form on all centered
functions. No lower bound on the instantaneous populations is needed.

## ii. Key results

- `gap_decay` integrates the dissipation identity with an exponential factor.
- `entropy_le_quadratic` includes populations on the boundary of the simplex.

## iii. Table of contents

- A. Centered flow
- B. Entropy comparison
- C. Testing the gap on a single sector

## iv. References

The proof uses the energy identity in `ReversibleFlow`.

-/

@[expose] public section

noncomputable section
open Finset

namespace ReversibleFlow

variable {ι : Type*} [Fintype ι] {q : ι → ℝ} {c : ι → ι → ℝ} {g : ℝ}

/-! ## A. Centered flow -/

/-- Weighted square norm, equal to chi-squared divergence on centered ratios. -/
def quadratic (q x : ι → ℝ) : ℝ := ∑ i, q i * x i ^ 2

/-- A variational lower bound on the spectral gap. -/
def Gap (c : ι → ι → ℝ) (q : ι → ℝ) (g : ℝ) : Prop :=
  ∀ x : ι → ℝ, ∑ i, q i * x i = 0 → g * quadratic q x ≤ production c x x

/-- Subtracting the equilibrium ratio leaves the currents unchanged. -/
lemma centered_evolves {x : ℝ → ι → ℝ} {t : ℝ} {d : ι → ℝ}
    (h : Evolves c q x t d) : Evolves c q (fun s i => x s i - 1) t d := by
  intro i
  exact ⟨(h i).1.sub_const 1, by simpa [inflow] using (h i).2⟩

private lemma quadratic_derivative {x : ℝ → ι → ℝ} {t : ℝ} {d : ι → ℝ}
    (hs : ∀ i j, c i j = c j i) (h : Evolves c q x t d) :
    HasDerivAt (fun s => quadratic q (x s)) (-(2 * production c (x t) (x t))) t := by
  have he := (hasDerivAt_energy hs h).const_mul (2 : ℝ)
  have hh : (fun s => 2 * ∑ i, q i * (x s i ^ 2 / 2)) = fun s => quadratic q (x s) := by
    funext s
    rw [mul_sum, quadratic]
    exact sum_congr rfl fun i _ => by ring
  rw [hh, mul_neg] at he
  exact he

/-- Exact exponent twice the gap for the squared norm of a centered solution. -/
lemma gap_decay {x : ℝ → ι → ℝ} {d : ℝ → ι → ℝ}
    (hs : ∀ i j, c i j = c j i) (hg : Gap c q g)
    (hx : ∀ s, Evolves c q x s (d s)) (hm : ∀ s, ∑ i, q i * x s i = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    quadratic q (x t) ≤ Real.exp (-(2 * g * t)) * quadratic q (x 0) := by
  have ha : Antitone (fun s => Real.exp (2 * g * s) * quadratic q (x s)) := by
    apply antitone_of_hasDerivAt_nonpos (fun s =>
      (((hasDerivAt_id' s).const_mul (2 * g)).exp).mul (quadratic_derivative hs (hx s)))
    intro s
    change Real.exp (2 * g * s) * (2 * g * 1) * quadratic q (x s) +
      Real.exp (2 * g * s) * -(2 * production c (x s) (x s)) ≤ 0
    nlinarith only [mul_le_mul_of_nonneg_left (hg (x s) (hm s)) (Real.exp_pos (2 * g * s)).le]
  rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _), mul_comm]
  simpa using ha ht

/-! ## B. Entropy comparison -/

private lemma log_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a * Real.log a - a * Real.log b ≤ b * (a / b - 1) ^ 2 + (a - b) := by
  rcases ha.eq_or_lt with h | h
  · rw [← h]
    simp
  rw [← mul_sub, ← Real.log_div h.ne' hb.ne']
  refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos h hb)) h.le).trans ?_
  exact le_of_eq (by field_simp; ring)

/-- The classical KL divergence is at most the Pearson divergence. -/
lemma entropy_le_quadratic {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1) :
    (∑ i, p i * Real.log (p i)) - ∑ i, p i * Real.log (q i) ≤
      quadratic q (fun i => p i / q i - 1) := by
  have h := sum_le_sum (s := univ) fun i _ => log_bound (hp i) (hq i)
  simpa only [sum_add_distrib, sum_sub_distrib, hp1, hq1, sub_self, add_zero, quadratic] using h

/-! ## C. Testing the gap on a single sector -/

variable [DecidableEq ι] {r : ι → ι → ℝ}

/-- A centered indicator bounds the gap by the escape rate divided by the
stationary mass outside the sector. Self-jumps cancel exactly. -/
lemma gap_escape (hq : ∀ i, 0 < q i) (hm : ∑ i, q i = 1)
    (hb : ∀ i j, q i * r i j = q j * r j i)
    (hg : Gap (fun i j => q i * r i j) q g) (i : ι) :
    g * (1 - q i) ≤ (∑ j, r i j) - r i i := by
  let f := fun j => (if i = j then (1 : ℝ) else 0) - q i
  let w := fun i j => q i * r i j
  have h0 : ∑ j, q j * f j = 0 := by
    simp [f, mul_sub, sum_sub_distrib, ← sum_mul, hm]
  have hqf : quadratic q f = q i * (1 - q i) := by
    unfold quadratic
    simp_rw [pow_two, ← mul_assoc]
    conv_lhs => arg 2; ext j; rhs; unfold f
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, h0, zero_mul, sub_zero]
    simp [f]
    ring
  have hz : ∑ j, inflow w f j = 0 := by
    simpa [production] using pairing w hb f (fun _ => 1)
  have he : production w f f = q i * ((∑ j, r i j) - r i i) := by
    have h := pairing w hb f f
    conv_lhs at h => arg 2; ext j; rhs; unfold f
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hz, zero_mul, sub_zero] at h
    have hi : inflow w f i = -(q i * ((∑ j, r i j) - r i i)) := by
      simp [inflow, f, w, mul_sub, sum_sub_distrib, ← mul_sum]
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true, hi] at h
    exact neg_injective h.symm
  have hh := hg f h0
  rw [hqf, he, mul_left_comm] at hh
  exact le_of_mul_le_mul_left hh (hq i)

/-- Every distinct pair has total outgoing intensity at least the gap. -/
lemma gap_pair (hq : ∀ i, 0 < q i) (hm : ∑ i, q i = 1) (hr : ∀ i, 0 ≤ r i i)
    (hb : ∀ i j, q i * r i j = q j * r j i)
    (hg : Gap (fun i j => q i * r i j) q g) (hg0 : 0 ≤ g) {i j : ι} (hne : i ≠ j) :
    g ≤ (∑ k, r i k) + ∑ k, r j k := by
  have hp : q i + q j ≤ 1 := by
    rw [← hm, ← sum_pair hne]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => (hq k).le
  nlinarith only [gap_escape hq hm hb hg i, gap_escape hq hm hb hg j, hr i, hr j,
    mul_le_mul_of_nonneg_left hp hg0]

/-- The symmetric two-state chain has gap at least two and outgoing sum exactly
two across the pair. Thus the pair bound cannot be increased. -/
lemma two_state_gap :
    let w := fun _ : Fin 2 => (1 / 2 : ℝ)
    let a := fun i j : Fin 2 => if i = j then (0 : ℝ) else 1
    Gap (fun i j => w i * a i j) w 2 ∧
      (∑ k, a 0 k) + (∑ k, a 1 k) = 2 := by
  constructor
  · intro x hx
    simp only [Fin.sum_univ_two] at hx
    norm_num [quadratic, production, Fin.sum_univ_two]
    have h : x 1 = -x 0 := by linarith
    rw [h]
    exact le_of_eq (by ring)
  · norm_num [Fin.sum_univ_two]

end ReversibleFlow
