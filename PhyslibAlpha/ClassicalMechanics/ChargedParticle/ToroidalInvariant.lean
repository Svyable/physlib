/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!

# Uniform magnetic moment control on circular field lines

Three first integrals give a bound independent of the elapsed time.

## i. Overview

Use a static azimuthal field of magnitude B depending only on cylindrical radius r.
Write u, v and w for radial, azimuthal and vertical velocity. The Lorentz equations
include the centrifugal and rotating basis terms. The parallel velocity v can vary
even when B is constant. Angular momentum converts radial confinement into control
of parallel energy, leaving only the change in the denominator of the moment.

## ii. Key results

- `ClassicalMechanics.Toroidal.integrals` gives the three conserved quantities.
- `ClassicalMechanics.Toroidal.uniform` bounds excursions and moment error.

## iii. Table of contents

- A. Circular field lines
- B. Uniform estimates

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition,
  charged particle motion. [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.Toroidal

open Set

/-!

## A. Circular field lines

-/

variable {r u v w B G : ℝ → ℝ} {a b α : ℝ}

/-- Squared speed in the rotating orthonormal frame. -/
def speedSq (u v w : ℝ → ℝ) (t : ℝ) : ℝ := u t ^ 2 + v t ^ 2 + w t ^ 2

/-- Lorentz dynamics away from the symmetry axis, with charge to mass ratio α. -/
def Orbit (B r u v w : ℝ → ℝ) (α t : ℝ) : Prop :=
  0 < r t ∧ HasDerivAt r (u t) t ∧
    HasDerivAt u (v t ^ 2 / r t - α * B (r t) * w t) t ∧
    HasDerivAt v (-(u t * v t) / r t) t ∧ HasDerivAt w (α * B (r t) * u t) t

private lemma endpoints {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, HasDerivAt g 0 t) : g b = g a := by
  rcases hab.eq_or_lt with rfl | hlt
  · rfl
  obtain ⟨_, _, hs⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hlt
    (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    (fun t ht => h t (Ioo_subset_Icc_self ht))
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hs.symm).resolve_right (sub_ne_zero.mpr hlt.ne'))

/-- Vertical canonical momentum, axial angular momentum and speed are conserved. -/
lemma integrals (hab : a ≤ b) (hg : ∀ z, HasDerivAt G (α * B z) z)
    (h : ∀ t ∈ Icc a b, Orbit B r u v w α t) :
    w b - G (r b) = w a - G (r a) ∧ r b * v b = r a * v a ∧
      speedSq u v w b = speedSq u v w a := by
  refine ⟨endpoints (g := fun t => w t - G (r t)) hab ?_,
    endpoints (g := fun t => r t * v t) hab ?_, endpoints hab ?_⟩
  · intro t ht
    obtain ⟨_, hr, _, _, hw⟩ := h t ht
    exact (hw.sub ((hg _).comp t hr)).congr_deriv (sub_self _)
  · intro t ht
    obtain ⟨hp, hr, _, hv, _⟩ := h t ht
    refine (hr.mul hv).congr_deriv ?_
    field_simp
    ring
  · intro t ht
    obtain ⟨hp, _, hu, hv, hw⟩ := h t ht
    refine (((hu.pow 2).add (hv.pow 2)).add (hw.pow 2)).congr_deriv ?_
    norm_num
    field_simp
    ring

/-!

## B. Uniform estimates

-/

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

/-- The magnetic moment per unit mass at time t. -/
def moment (B r u w : ℝ → ℝ) (t : ℝ) : ℝ := ((u t ^ 2 + w t ^ 2) / 2) / B (r t)

/-- Radial displacement and moment variation are both of order inverse charge to mass
ratio on arbitrarily long orbit segments. Only the initial radius enters the bound. -/
lemma uniform {m L : ℝ} (hab : a ≤ b) (hα : 0 < α) (hm : 0 < m)
    (hb : ∀ z, m ≤ B z) (hL : 0 ≤ L) (hl : ∀ y z, |B z - B y| ≤ L * |z - y|)
    (hg : ∀ z, HasDerivAt G (α * B z) z) (h : ∀ t ∈ Icc a b, Orbit B r u v w α t) :
    let S := Real.sqrt (speedSq u v w a)
    let D := 2 * S / (α * m)
    |r b - r a| ≤ D ∧ |moment B r u w b - moment B r u w a| ≤
      (D * S / r a * (S + S) / 2) / m + (speedSq u v w a / 2) * (L * D) / (m * m) := by
  intro S D
  obtain ⟨hp, hj, he⟩ := integrals hab hg h
  have hr := (h a (left_mem_Icc.mpr hab)).1
  have hs : 0 ≤ S := Real.sqrt_nonneg _
  have vel (t : ℝ) (ht : speedSq u v w t = speedSq u v w a) :
      |w t| ≤ S ∧ |v t| ≤ S := by
    unfold S
    rw [← ht]
    constructor <;> apply Real.le_sqrt_of_sq_le <;> rw [sq_abs] <;> unfold speedSq <;>
      nlinarith [sq_nonneg (u t), sq_nonneg (v t), sq_nonneg (w t)]
  obtain ⟨hwa, hva⟩ := vel a rfl
  obtain ⟨hwb, hvb⟩ := vel b he
  have hd : |r b - r a| ≤ D := by
    apply (le_div_iff₀ (mul_pos hα hm)).mpr
    rw [mul_comm]
    apply (primitive_bound hα hb hg (r a) (r b)).trans
    rw [show G (r b) - G (r a) = w b - w a by linarith, two_mul]
    exact (abs_sub _ _).trans (add_le_add hwb hwa)
  have hv : |v a - v b| ≤ D * S / r a := by
    apply (le_div_iff₀ hr).mpr
    rw [← abs_of_pos hr, ← abs_mul, show (v a - v b) * r a = (r b - r a) * v b by
      linarith, abs_mul]
    exact mul_le_mul hd hvb (abs_nonneg _) ((abs_nonneg _).trans hd)
  let E (t : ℝ) := (u t ^ 2 + w t ^ 2) / 2
  have hn : 0 ≤ E a := by unfold E; positivity
  have hd' := (abs_nonneg _).trans hd
  have de : |E b - E a| ≤ D * S / r a * (S + S) / 2 := by
    have eq : E b - E a = (v a - v b) * (v a + v b) / 2 := by
      unfold E
      unfold speedSq at he
      linarith
    rw [eq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (mul_le_mul hv ((abs_add_le _ _).trans
      (add_le_add hva hvb)) (abs_nonneg _) (by positivity)) (by norm_num)
  have ha := hm.trans_le (hb (r a))
  have hc := hm.trans_le (hb (r b))
  refine ⟨hd, ?_⟩
  change |E b / B (r b) - E a / B (r a)| ≤ _
  apply (abs_sub_le _ (E a / B (r b)) _).trans
  apply add_le_add
  · rw [← sub_div, abs_div, abs_of_pos hc]
    exact div_le_div₀ ((abs_nonneg _).trans de) de hm (hb _)
  · rw [div_sub_div _ _ hc.ne' ha.ne', mul_comm (B (r b)) (E a), ← mul_sub, abs_div,
      abs_mul, abs_of_nonneg hn, abs_of_pos (mul_pos hc ha), abs_sub_comm]
    have he' : E a ≤ speedSq u v w a / 2 := by
      unfold E speedSq
      nlinarith [sq_nonneg (v a)]
    exact div_le_div₀ (mul_nonneg (hn.trans he') (mul_nonneg hL hd'))
      (mul_le_mul he' ((hl _ _).trans (mul_le_mul_of_nonneg_left hd hL))
        (abs_nonneg _) (hn.trans he')) (mul_pos hm hm) (mul_le_mul (hb _) (hb _) hm.le hc.le)

end ClassicalMechanics.Toroidal
