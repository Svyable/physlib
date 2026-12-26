/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import PhyslibAlpha.Relativity.General.Bondi.Memory

/-!
# Angular degree doubling for vacuum Bondi news

The highest news coefficients drive mass-aspect evolution at twice the degree.

## i. Overview

Work in axisymmetry with the cosine of colatitude as polynomial variable.
In an orthonormal polar frame the double divergence of the plus component p
is the second derivative of (1 - X²)p, which does not raise degree.
The cross component enters the squared norm but not this divergence.
At twice any positive degree bound, the only contribution to mass loss is
the sum of the squares of the two leading news coefficients.
The statement concerns monomials, with no spherical harmonic normalization.

## ii. Key results

- `mass_double_degree` identifies the exact endpoint coefficient.
- `top_news_zero_iff` characterizes when that coefficient is unchanged.

## iii. Table of contents

- A. Polynomial form of the vacuum constraint
- B. Leading coefficients

## iv. References

* Direct consequence of the vacuum constraint in `Bondi.Memory`.
-/

@[expose] public section

namespace GeneralRelativity.Bondi

open Set

open Polynomial

/-!
## A. Polynomial form of the vacuum constraint
-/

/-- Axisymmetric double divergence of an electric tensor component. -/
noncomputable def angularDiv (P : ℝ[X]) : ℝ[X] :=
  derivative (derivative ((1 - X ^ 2) * P))

/-- Coefficientwise Bondi constraint for polynomial mass aspect and two news components.
The angular degrees are allowed to vary with retarded time. -/
structure PolynomialBalance (m p q : ℝ → ℝ[X]) : Prop where
  /-- Continuous plus coefficients. -/
  plus : ∀ k, Continuous (fun u => (p u).coeff k)
  /-- Continuous cross coefficients. -/
  cross : ∀ k, Continuous (fun u => (q u).coeff k)
  /-- Project the vacuum mass-aspect equation onto each monomial. -/
  mass : ∀ u k, HasDerivAt (fun t => (m t).coeff k)
    (((angularDiv (p u)).coeff k - ((p u ^ 2).coeff k + (q u ^ 2).coeff k)) / 4) u

/-- The two derivatives offset the two powers of the polar weight. -/
lemma angularDiv_coeff (P : ℝ[X]) (k : ℕ) :
    (angularDiv P).coeff k =
      (P.coeff (k + 2) - P.coeff k) * ((k : ℝ) + 2) * ((k : ℝ) + 1) := by
  unfold angularDiv
  rw [coeff_derivative, coeff_derivative, sub_mul, one_mul, coeff_sub]
  rw [show k + 1 + 1 = k + 2 from rfl, coeff_X_pow_mul P 2 k]
  push_cast
  ring

/-!
## B. Leading coefficients
-/

variable {m p q : ℝ → ℝ[X]} {n : ℕ} {a b : ℝ}

private lemma double_rate (h : PolynomialBalance m p q) (hn : 0 < n) {u : ℝ}
    (hp : (p u).natDegree ≤ n) (hq : (q u).natDegree ≤ n) :
    HasDerivAt (fun t => -4 * (m t).coeff (n + n))
      ((p u).coeff n ^ 2 + (q u).coeff n ^ 2) u := by
  have hd := h.mass u (n + n)
  have hh : (angularDiv (p u)).coeff (n + n) = 0 := by
    rw [angularDiv_coeff, coeff_eq_zero_of_natDegree_lt (hp.trans_lt (by omega :
      n < n + n + 2)), coeff_eq_zero_of_natDegree_lt (hp.trans_lt (by omega : n < n + n))]
    ring
  rw [hh, pow_two, pow_two, coeff_mul_add_eq_of_natDegree_le hp hp,
    coeff_mul_add_eq_of_natDegree_le hq hq] at hd
  convert hd.const_mul (-4) using 1
  ring

/-- Integrating the leading coefficient requires a degree bound only inside the window. -/
lemma mass_double_degree (h : PolynomialBalance m p q) (hn : 0 < n) (hab : a ≤ b)
    (hp : ∀ u ∈ Icc a b, (p u).natDegree ≤ n)
    (hq : ∀ u ∈ Icc a b, (q u).natDegree ≤ n) :
    4 * ((m a).coeff (n + n) - (m b).coeff (n + n)) =
      radiation (fun t => (p t).coeff n) (fun t => (q t).coeff n) a b := by
  have hd (u : ℝ) (hu : u ∈ uIcc a b) :
      HasDerivAt (fun t => -4 * (m t).coeff (n + n))
        ((p u).coeff n ^ 2 + (q u).coeff n ^ 2) u := by
    rw [uIcc_of_le hab] at hu
    exact double_rate h hn (hp u hu) (hq u hu)
  have hc : Continuous (fun t => (p t).coeff n ^ 2 + (q t).coeff n ^ 2) :=
    ((h.plus n).pow 2).add ((h.cross n).pow 2)
  unfold radiation
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  ring

/-- No cancellation in retarded time can hide a nonzero top mode in this coefficient. -/
lemma top_news_zero_iff (h : PolynomialBalance m p q) (hn : 0 < n) (hab : a < b)
    (hp : ∀ u ∈ Icc a b, (p u).natDegree ≤ n)
    (hq : ∀ u ∈ Icc a b, (q u).natDegree ≤ n) :
    (m b - m a).coeff (n + n) = 0 ↔
      ∀ u ∈ Icc a b, (p u).coeff n = 0 ∧ (q u).coeff n = 0 := by
  rw [← radiation_zero_iff (h.plus n) (h.cross n) hab,
    ← mass_double_degree h hn hab.le hp hq, coeff_sub]
  constructor <;> intro he <;> linarith

end GeneralRelativity.Bondi
