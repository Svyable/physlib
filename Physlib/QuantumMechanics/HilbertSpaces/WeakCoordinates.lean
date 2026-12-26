/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.QuantumMechanics.HilbertSpaces.ProjectiveRetrodiction
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!

# Exact postselection cost of weak coordinates

## i. Overview

A pair of normalized, nonorthogonal preparation and selection vectors assigns a complex
weight to each member of an orthonormal basis. These weights sum to one. Cauchy--Schwarz
prices the undisturbed selection probability by the reciprocal squared total variation,
and an explicit square-root coordinate construction attains the price for every such weight
vector. The cost is the success probability without an intermediate measurement; it must
not be identified with the retained weight of an actual binary query. The normalized coordinate
interpretation requires nonzero overlap; no statement is made about conditioning on a null event.

For confidence thresholds at least one half, the imaginary part of a weight only makes
the binary confidence constraint harder and increases the total variation. The resulting
real constraint is an interval, equivalently two linear inequalities including the legal
boundary where the upper inequality is vacuous. The real pruning and real lift apply to arbitrary overlapping
families of requested subsets; they establish feasible-set and objective preservation,
not an implementation of an optimization solver.

## ii. Key results

- `QuantumMechanics.weakCoordinate_sum`: complex weights sum to one.
- `QuantumMechanics.weakCoordinate_cost_le`: squared total-variation bound.
- `QuantumMechanics.exists_weakCoordinate_sharp`: every complex weight vector is attainable at
  its optimal undisturbed selection probability.
- `QuantumMechanics.confidence_constraint_re`: imaginary-part pruning.
- `QuantumMechanics.real_confidence_iff`: two linear inequalities.
- `QuantumMechanics.weakBinaryWeight_confidence_iff`: normalized confidence ratio.
- `QuantumMechanics.real_prune_confidence`, `QuantumMechanics.real_lift_confidence`: simultaneous
  real feasible-set transfer without increasing total variation.

## iii. Table of contents

- A. Weak coordinates and sharp total-variation cost
- B. Real pruning in confidence constraints

## iv. References

* Y. Aharonov, P. G. Bergmann and J. L. Lebowitz, Time Symmetry in the Quantum Process
  of Measurement, Phys. Rev. 134 (1964), B1410. DOI: 10.1103/PhysRev.134.B1410.
* Y. Aharonov and L. Vaidman, Complete description of a quantum system at a given time,
  J. Phys. A: Math. Gen. 24 (1991), 2315--2328.

-/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace QuantumMechanics

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-!

## A. Weak coordinates and sharp total-variation cost

-/

/-- Normalized complex coordinate of a nonorthogonal preparation and final selection
relative to a given orthonormal basis. Its physical interpretation requires nonzero overlap. -/
noncomputable def weakCoordinate (B : OrthonormalBasis ι ℂ H) (a b : H) (i : ι) : ℂ :=
  (⟪b, B i⟫_ℂ * ⟪B i, a⟫_ℂ) / ⟪b, a⟫_ℂ

lemma weakCoordinate_sum (B : OrthonormalBasis ι ℂ H) (a b : H)
    (ht : ⟪b, a⟫_ℂ ≠ 0) : ∑ i, weakCoordinate B a b i = 1 := by
  simp only [weakCoordinate, ← Finset.sum_div, B.sum_inner_mul_inner]
  exact div_self ht

/-- The undisturbed selection probability is priced by the total variation of the
normalized complex coordinate vector. The product form avoids division by zero. -/
lemma weakCoordinate_cost_le (B : OrthonormalBasis ι ℂ H) (a b : H)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ht : ⟪b, a⟫_ℂ ≠ 0) :
    ‖⟪b, a⟫_ℂ‖ ^ 2 * (∑ i, ‖weakCoordinate B a b i‖) ^ 2 ≤ 1 := by
  have hn : ‖⟪b, a⟫_ℂ‖ ≠ 0 := norm_ne_zero_iff.mpr ht
  have he : ‖⟪b, a⟫_ℂ‖ * (∑ i, ‖weakCoordinate B a b i‖) =
      ∑ i, ‖⟪b, B i⟫_ℂ‖ * ‖⟪B i, a⟫_ℂ‖ := by
    simp only [weakCoordinate, norm_div, norm_mul, ← Finset.sum_div]
    field_simp
  calc
    _ = (∑ i, ‖⟪b, B i⟫_ℂ‖ * ‖⟪B i, a⟫_ℂ‖) ^ 2 := by rw [← mul_pow, he]
    _ ≤ 1 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
        (fun i => ‖⟪b, B i⟫_ℂ‖) (fun i => ‖⟪B i, a⟫_ℂ‖)
      simpa [B.sum_sq_norm_inner_left, B.sum_sq_norm_inner_right, ha, hb] using h

private lemma norm_sum_one_le_sum_norm (w : ι → ℂ) (hw : ∑ i, w i = 1) :
    1 ≤ ∑ i, ‖w i‖ := by
  have h := norm_sum_le (Finset.univ : Finset ι) w
  simpa [hw] using h

/-- Every normalized complex weight vector has an optimal pair of unit preparation and
selection vectors. The undisturbed overlap probability attains the total-variation price. -/
lemma exists_weakCoordinate_sharp (B : OrthonormalBasis ι ℂ H) (w : ι → ℂ)
    (hw : ∑ i, w i = 1) :
    ∃ a b : H, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ⟪b, a⟫_ℂ ≠ 0 ∧
      (∀ i, weakCoordinate B a b i = w i) ∧
      ‖⟪b, a⟫_ℂ‖ ^ 2 = 1 / (∑ i, ‖w i‖) ^ 2 := by
  classical
  let L : ℝ := ∑ i, ‖w i‖
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (norm_sum_one_le_sum_norm w hw)
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  let x : ι → ℂ := fun i => (Real.sqrt (‖w i‖ / L) : ℂ)
  let y : ι → ℂ := fun i => if w i = 0 then 0 else (star (w i) / (‖w i‖ : ℂ)) * x i
  have hx i : ‖x i‖ ^ 2 = ‖w i‖ / L := by
    rw [show x i = (Real.sqrt (‖w i‖ / L) : ℂ) from rfl, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (div_nonneg (norm_nonneg _) hL.le)]
  have hy i : ‖y i‖ ^ 2 = ‖w i‖ / L := by
    by_cases hi : w i = 0
    · simp [y, hi]
    · rw [show y i = (star (w i) / (‖w i‖ : ℂ)) * x i by simp [y, hi],
        norm_mul, norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hi), one_mul, hx]
  have hprod i : star (y i) * x i = w i / (L : ℂ) := by
    by_cases hi : w i = 0
    · simp [y, hi]
    · have hi' : (‖w i‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hi
      have hconj : star (y i) = (w i / (‖w i‖ : ℂ)) * x i := by
        simp [y, hi, x]
      have hxx : x i * x i = ((‖w i‖ / L : ℝ) : ℂ) := by
        change (Real.sqrt (‖w i‖ / L) : ℂ) * (Real.sqrt (‖w i‖ / L) : ℂ) = _
        exact_mod_cast Real.mul_self_sqrt (div_nonneg (norm_nonneg _) hL.le)
      calc
        star (y i) * x i = (w i / (‖w i‖ : ℂ)) * (x i * x i) := by rw [hconj]; ring
        _ = _ := by rw [hxx, Complex.ofReal_div]; field_simp
  let a := B.repr.symm (WithLp.toLp 2 x)
  let b := B.repr.symm (WithLp.toLp 2 y)
  have ha i : ⟪B i, a⟫_ℂ = x i := by
    rw [← B.repr_apply_apply]
    change B.repr (B.repr.symm (WithLp.toLp 2 x)) i = x i
    rw [LinearIsometryEquiv.apply_symm_apply]
  have hb i : ⟪b, B i⟫_ℂ = star (y i) := by
    rw [← inner_conj_symm, ← B.repr_apply_apply]
    change star (B.repr (B.repr.symm (WithLp.toLp 2 y)) i) = star (y i)
    rw [LinearIsometryEquiv.apply_symm_apply]
  have haNorm : ‖a‖ = 1 := by
    have hs : ‖a‖ ^ 2 = 1 := by
      rw [← B.sum_sq_norm_inner_right]
      simp_rw [ha, hx, ← Finset.sum_div]
      exact div_self hL.ne'
    rw [← Real.sqrt_sq (norm_nonneg a), hs, Real.sqrt_one]
  have hbNorm : ‖b‖ = 1 := by
    have hs : ‖b‖ ^ 2 = 1 := by
      rw [← B.sum_sq_norm_inner_left]
      simp_rw [hb, norm_star, hy, ← Finset.sum_div]
      exact div_self hL.ne'
    rw [← Real.sqrt_sq (norm_nonneg b), hs, Real.sqrt_one]
  have ht : ⟪b, a⟫_ℂ = 1 / (L : ℂ) := by
    rw [← B.sum_inner_mul_inner]
    simp_rw [hb, ha, hprod, ← Finset.sum_div, hw]
  refine ⟨a, b, haNorm, hbNorm, ?_, ?_, ?_⟩
  · rw [ht]
    exact div_ne_zero one_ne_zero hLc
  · intro i
    rw [weakCoordinate, hb, ha, hprod, ht]
    field_simp
  · rw [ht, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hL.le, div_pow, one_pow]

/-!

## B. Real pruning in confidence constraints

-/

/-- When the ratio of the rejected to accepted amplitude is at most one, removing the imaginary
part cannot make the binary confidence constraint worse. -/
lemma confidence_constraint_re (k : ℝ) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (z : ℂ)
    (h : ‖1 - z‖ ≤ k * ‖z‖) : |1 - z.re| ≤ k * |z.re| := by
  have hsq : ‖1 - z‖ ^ 2 ≤ (k * ‖z‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm] at hsq
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im] at hsq
  have hk : 0 ≤ 1 - k ^ 2 := by nlinarith only [hk0, hk1, mul_nonneg hk0 (sub_nonneg.mpr hk1)]
  have hz := mul_nonneg hk (sq_nonneg z.im)
  have hreal : (1 - z.re) ^ 2 ≤ k ^ 2 * z.re ^ 2 := by nlinarith only [hsq, hz]
  have hreal' : |1 - z.re| ^ 2 ≤ (k * |z.re|) ^ 2 := by
    simpa [mul_pow, sq_abs] using hreal
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hk0 (abs_nonneg _))).mp hreal'

/-- The real confidence constraint has a linear feasible region. For k = 1 the upper
inequality becomes vacuous; no division by zero is introduced. -/
lemma real_confidence_iff (k x : ℝ) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    |1 - x| ≤ k * |x| ↔ 1 ≤ (1 + k) * x ∧ (1 - k) * x ≤ 1 := by
  constructor
  · intro h
    have hx : 0 < x := by
      by_contra hn
      have hx0 : x ≤ 0 := le_of_not_gt hn
      rw [abs_of_nonneg (by linarith : 0 ≤ 1 - x), abs_of_nonpos hx0] at h
      nlinarith only [h, mul_nonneg (sub_nonneg.mpr hk1) (neg_nonneg.mpr hx0)]
    rw [abs_of_pos hx, abs_le] at h
    constructor <;> nlinarith only [h.1, h.2]
  · rintro ⟨hl, hu⟩
    have hx : 0 ≤ x := by
      by_contra hn
      have hxlt : x < 0 := lt_of_not_ge hn
      have hh := mul_neg_of_pos_of_neg (by linarith : 0 < 1 + k) hxlt
      linarith only [hl, hh]
    rw [abs_of_nonneg hx, abs_le]
    constructor <;> nlinarith only [hl, hu]

/-- The normalized binary affirmative weight of a weak coordinate sum. Its denominator is
strictly positive because a complex number and its complement cannot both vanish. -/
noncomputable def weakBinaryWeight (z : ℂ) : ℝ :=
  ‖z‖ ^ 2 / (‖z‖ ^ 2 + ‖1 - z‖ ^ 2)

lemma weakBinaryWeight_confidence_iff (k : ℝ) (hk : 0 ≤ k) (z : ℂ) :
    1 / (1 + k ^ 2) ≤ weakBinaryWeight z ↔ ‖1 - z‖ ≤ k * ‖z‖ := by
  have hd : 0 < ‖z‖ ^ 2 + ‖1 - z‖ ^ 2 := by
    by_cases hz : z = 0
    · simp [hz]
    · have hpos := sq_pos_of_pos (norm_pos_iff.mpr hz)
      linarith only [hpos, sq_nonneg ‖1 - z‖]
  unfold weakBinaryWeight
  rw [div_le_div_iff₀ (by positivity) hd,
    ← sq_le_sq₀ (norm_nonneg (1 - z)) (mul_nonneg hk (norm_nonneg z)), mul_pow]
  constructor <;> intro h <;> nlinarith only [h]

/-- Simultaneous real pruning works for an arbitrary family of overlapping binary subsets,
without increasing total variation. -/
lemma real_prune_confidence {τ : Type*} (w : ι → ℂ) (hw : ∑ i, w i = 1)
    (S : τ → Finset ι) (k : τ → ℝ) (hk0 : ∀ j, 0 ≤ k j) (hk1 : ∀ j, k j ≤ 1)
    (h : ∀ j, ‖1 - ∑ i ∈ S j, w i‖ ≤ k j * ‖∑ i ∈ S j, w i‖) :
    ∃ x : ι → ℝ, (∑ i, x i = 1) ∧ (∑ i, |x i| ≤ ∑ i, ‖w i‖) ∧
      ∀ j, 1 ≤ (1 + k j) * (∑ i ∈ S j, x i) ∧ (1 - k j) * (∑ i ∈ S j, x i) ≤ 1 := by
  refine ⟨fun i => (w i).re, ?_, Finset.sum_le_sum (fun i _ => Complex.abs_re_le_norm _), ?_⟩
  · simpa [Complex.re_sum] using congrArg Complex.re hw
  · intro j
    have hr := (real_confidence_iff (k j) ((∑ i ∈ S j, w i).re) (hk0 j) (hk1 j)).mp
      (confidence_constraint_re (k j) (hk0 j) (hk1 j) _ (h j))
    simpa [Complex.re_sum] using hr

/-- Every real solution of the confidence inequalities lifts back to a complex solution
without any increase in total variation. -/
lemma real_lift_confidence {τ : Type*} (x : ι → ℝ) (hx : ∑ i, x i = 1)
    (S : τ → Finset ι) (k : τ → ℝ) (hk0 : ∀ j, 0 ≤ k j) (hk1 : ∀ j, k j ≤ 1)
    (h : ∀ j, 1 ≤ (1 + k j) * (∑ i ∈ S j, x i) ∧ (1 - k j) * (∑ i ∈ S j, x i) ≤ 1) :
    ∃ w : ι → ℂ, (∑ i, w i = 1) ∧ (∑ i, ‖w i‖ = ∑ i, |x i|) ∧
      ∀ j, ‖1 - ∑ i ∈ S j, w i‖ ≤ k j * ‖∑ i ∈ S j, w i‖ := by
  refine ⟨fun i => (x i : ℂ), ?_, ?_, ?_⟩
  · change ∑ i, (x i : ℂ) = 1
    rw [← Complex.ofReal_sum, hx, Complex.ofReal_one]
  · simp [Complex.norm_real, Real.norm_eq_abs]
  · intro j
    have hsum : (∑ i ∈ S j, (x i : ℂ)) = ((∑ i ∈ S j, x i : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hsum, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (real_confidence_iff _ _ (hk0 j) (hk1 j)).mpr (h j)

end QuantumMechanics
