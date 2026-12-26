/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!

# Guiding centre error in a straight magnetic field

A componentwise displacement estimate from the planar Lorentz equations.

## i. Overview

Use axes with the magnetic field in the third direction. Write `u` and `v` for
the first and second velocity components. The second component of the Lorentz
equation is `v' = f - ω u`, where `ω = q B / m` and `f = q E₂ / m`. All fields
are sampled on the actual particle trajectory. The signed reciprocal frequency
`κ` satisfies `κ ω = 1`. The comparison displacement `D` has rate `κ f = E₂ / B`.

The estimate separates the finite gyroradius at each endpoint from the accumulation
of error due to the variation of the reciprocal frequency. Rotating the two axes
gives the other component. This is a straight field estimate with no assumption
of periodic motion or averaging over phase.

## ii. Key results

- `ClassicalMechanics.GuidingCentre.hasDerivAt_error` isolates the residual drift.
- `ClassicalMechanics.GuidingCentre.displacement_le` bounds the actual orbit error.
- `ClassicalMechanics.GuidingCentre.slab_bounds` bounds motion and magnetic moment uniformly.

## iii. Table of contents

- A. Lorentz cancellation
- B. Finite time error
- C. Static slab fields

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition,
  charged particle motion. [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.GuidingCentre

open Set

variable {x u v κ ω f D k : ℝ → ℝ}

/-!

## A. Lorentz cancellation

-/

/-- The coordinate of the instantaneous centre relative to the integrated electric drift. -/
def error (x v κ D : ℝ → ℝ) (t : ℝ) : ℝ := x t + κ t * v t - D t

/-- The transverse Lorentz equation cancels the fast velocity exactly. -/
lemma hasDerivAt_error {t u₀ ω₀ f₀ k₀ : ℝ} (hx : HasDerivAt x u₀ t)
    (hv : HasDerivAt v (f₀ - ω₀ * u₀) t) (hk : HasDerivAt κ k₀ t)
    (hd : HasDerivAt D (κ t * f₀) t) (hi : κ t * ω₀ = 1) :
    HasDerivAt (error x v κ D) (k₀ * v t) t := by
  refine ((hx.add (hk.mul hv)).sub hd).congr_deriv ?_
  linear_combination -u₀ * hi

/-!

## B. Finite time error

-/

/-- The raw displacement differs from the integrated electric drift by at most
two gyroradius bounds and a term proportional to the reciprocal frequency rate. -/
lemma displacement_le {a b R K V : ℝ} (hab : a ≤ b)
    (hx : ∀ t ∈ Icc a b, HasDerivAt x (u t) t)
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (f t - ω t * u t) t)
    (hk : ∀ t ∈ Icc a b, HasDerivAt κ (k t) t)
    (hd : ∀ t ∈ Icc a b, HasDerivAt D (κ t * f t) t)
    (hi : ∀ t ∈ Icc a b, κ t * ω t = 1)
    (hr : ∀ t ∈ Icc a b, |κ t * v t| ≤ R)
    (hK : ∀ t ∈ Ioo a b, |k t| ≤ K) (hV : ∀ t ∈ Ioo a b, |v t| ≤ V) :
    |x b - x a - (D b - D a)| ≤ 2 * R + K * V * (b - a) := by
  have ha := hr a (left_mem_Icc.mpr hab)
  have hb := hr b (right_mem_Icc.mpr hab)
  rcases hab.eq_or_lt with rfl | hlt
  · have := (abs_nonneg _).trans ha
    simpa using mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) this
  have he (t : ℝ) (ht : t ∈ Icc a b) :=
    hasDerivAt_error (hx t ht) (hv t ht) (hk t ht) (hd t ht) (hi t ht)
  obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope (error x v κ D) (fun t => k t * v t)
    hlt (fun t ht => (he t ht).continuousAt.continuousWithinAt)
    (fun t ht => he t (Ioo_subset_Icc_self ht))
  have he' : |error x v κ D b - error x v κ D a| ≤ K * V * (b - a) := by
    have hn := sub_pos.mpr hlt
    rw [← div_le_iff₀ hn, ← abs_of_pos hn, ← abs_div, ← hs, abs_mul]
    exact mul_le_mul (hK c hc) (hV c hc) (abs_nonneg _) ((abs_nonneg _).trans (hK c hc))
  rw [show x b - x a - (D b - D a) =
    κ a * v a - κ b * v b + (error x v κ D b - error x v κ D a) by unfold error; ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ he')
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add ha hb)

/-!

## C. Static slab fields

For a static field of strength `B(x)` in the third direction and no electric field,
the second canonical momentum and the transverse kinetic energy are conserved.
A positive lower field bound then confines the first coordinate for all elapsed times.
Here `α` is the positive charge to mass ratio and `G` is a primitive of `α B`.

-/

/-- Perpendicular kinetic energy per unit mass. -/
def specificEnergy (u v : ℝ → ℝ) (t : ℝ) : ℝ := (u t * u t + v t * v t) / 2

private lemma endpoints {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, HasDerivAt g 0 t) : g b = g a := by
  rcases hab.eq_or_lt with rfl | hlt
  · rfl
  obtain ⟨_, _, hs⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hlt
    (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    (fun t ht => h t (Ioo_subset_Icc_self ht))
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hs.symm).resolve_right (sub_ne_zero.mpr hlt.ne'))

/-- The two independent first integrals used to bound excursions in a slab. -/
lemma slab_integrals {B G : ℝ → ℝ} {a b α : ℝ} (hab : a ≤ b)
    (hg : ∀ z, HasDerivAt G (α * B z) z)
    (hx : ∀ t ∈ Icc a b, HasDerivAt x (u t) t)
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (α * B (x t) * v t) t)
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (-(α * B (x t)) * u t) t) :
    v b + G (x b) = v a + G (x a) ∧ specificEnergy u v b = specificEnergy u v a := by
  constructor
  · refine endpoints (g := fun t => v t + G (x t)) hab fun t ht => ?_
    refine ((hv t ht).add ((hg (x t)).comp t (hx t ht))).congr_deriv ?_
    ring
  · refine endpoints hab fun t ht => ?_
    have hd := ((hu t ht).mul (hu t ht)).add ((hv t ht).mul (hv t ht))
    refine (hd.div_const 2).congr_deriv ?_
    ring

private lemma primitive_bound {G B : ℝ → ℝ} {m α : ℝ}
    (hα : 0 < α) (hb : ∀ z, m ≤ B z) (hg : ∀ z, HasDerivAt G (α * B z) z)
    (y z : ℝ) : α * m * |z - y| ≤ |G z - G y| := by
  have aux (r s : ℝ) (h : r < s) : α * m * |s - r| ≤ |G s - G r| := by
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope G (fun w => α * B w) h
      (fun w _ => (hg w).continuousAt.continuousWithinAt) (fun w _ => hg w)
    rw [abs_of_pos (sub_pos.mpr h)]
    apply le_trans _ (le_abs_self _)
    rw [← (eq_div_iff (sub_ne_zero.mpr h.ne')).mp hc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb c) hα.le) (sub_nonneg.mpr h.le)
  rcases lt_trichotomy y z with h | rfl | h
  · exact aux y z h
  · simp
  · rw [abs_sub_comm z y, abs_sub_comm (G z) (G y)]
    exact aux z y h

private lemma speed_bound (u v : ℝ → ℝ) (t : ℝ) :
    |v t| ≤ Real.sqrt (2 * specificEnergy u v t) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  unfold specificEnergy
  nlinarith [sq_nonneg (u t)]

/-- For a Lipschitz slab field, both displacement across the slab and variation of
magnetic moment per unit mass have bounds independent of elapsed time. -/
lemma slab_bounds {B G : ℝ → ℝ} {a b α m L : ℝ} (hab : a ≤ b)
    (hα : 0 < α) (hm : 0 < m) (hb : ∀ z, m ≤ B z) (hL : 0 ≤ L)
    (hl : ∀ y z, |B z - B y| ≤ L * |z - y|) (hg : ∀ z, HasDerivAt G (α * B z) z)
    (hx : ∀ t ∈ Icc a b, HasDerivAt x (u t) t)
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (α * B (x t) * v t) t)
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (-(α * B (x t)) * u t) t) :
    let E := specificEnergy u v a
    let R := 2 * Real.sqrt (2 * E) / (α * m)
    |x b - x a| ≤ R ∧ |specificEnergy u v b / B (x b) - E / B (x a)| ≤ E * (L * R) / (m * m) := by
  intro E R
  obtain ⟨hp, he⟩ := slab_integrals hab hg hx hu hv
  have he' : specificEnergy u v b = E := he
  have hd : |x b - x a| ≤ R := by
    apply (le_div_iff₀ (mul_pos hα hm)).mpr
    rw [mul_comm]
    apply (primitive_bound hα hb hg (x a) (x b)).trans
    rw [show G (x b) - G (x a) = v a - v b by linarith, two_mul]
    apply (abs_sub _ _).trans
    exact add_le_add (speed_bound u v a) (by rw [← he']; exact speed_bound u v b)
  have ha := hm.trans_le (hb (x a))
  have hc := hm.trans_le (hb (x b))
  have hn : 0 ≤ E := by
    unfold E specificEnergy
    nlinarith [sq_nonneg (u a), sq_nonneg (v a)]
  refine ⟨hd, ?_⟩
  rw [he', div_sub_div _ _ hc.ne' ha.ne', mul_comm (B (x b)) E, ← mul_sub, abs_div,
    abs_mul, abs_of_nonneg hn,
    abs_of_pos (mul_pos hc ha), abs_sub_comm]
  exact div_le_div₀ (mul_nonneg hn (mul_nonneg hL ((abs_nonneg _).trans hd)))
    (mul_le_mul_of_nonneg_left
      ((hl (x a) (x b)).trans (mul_le_mul_of_nonneg_left hd hL)) hn)
    (mul_pos hm hm) (mul_le_mul (hb _) (hb _) hm.le hc.le)

end ClassicalMechanics.GuidingCentre
