/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!

# Mirror trapping and amplitude selection

Particle trapping sets a velocity scale. The feedback law determines whether growth stops.

## i. Overview

For a frozen sinusoidal well with unit moment and amplitude A = y², particles
launched at its bottom with speed below 2y cannot reach the crest. We compare
two reduced closures using this width. In the first, each unit of trapped
velocity width reduces the logarithmic growth rate by a fixed amount. In the
second, a constant drive balances the product of width and amplitude derivative.
These are separate constitutive hypotheses. Neither follows from frozen orbits.
The first closure is a model for a flat resonant population, the second describes
the secular scaling of a driven plasma.

## ii. Key results

- `FluidDynamics.MirrorTrapping.exclusion` proves crest exclusion from particle dynamics.
- `FluidDynamics.MirrorTrapping.saturation` proves convergence under width feedback.
- `FluidDynamics.MirrorTrapping.driven` gives the cubic law under persistent drive.

## iii. Table of contents

- A. Trapped particles
- B. Competing closures

## iv. References

* F. Rincon, A. A. Schekochihin and S. C. Cowley, Nonlinear mirror instability,
  for the driven regime. [ref: rincon_mirror_2015]
-/

@[expose] public noncomputable section

namespace FluidDynamics.MirrorTrapping

open Real Set Filter
open scoped Topology

/-!

## A. Trapped particles

-/

private lemma endpoints {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, HasDerivAt g 0 t) : g b = g a := by
  rcases hab.eq_or_lt with rfl | hlt
  · rfl
  obtain ⟨_, _, hs⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hlt
    (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    (fun t ht => h t (Ioo_subset_Icc_self ht))
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hs.symm).resolve_right (sub_ne_zero.mpr hlt.ne'))

/-- Energy conservation below the separatrix excludes the crest of a sinusoidal well. -/
lemma exclusion {z v : ℝ → ℝ} {a b y : ℝ} (hab : a ≤ b) (hz : z a = 0)
    (hv : |v a| < 2 * y) (h : ∀ t ∈ Icc a b, HasDerivAt z (v t) t)
    (g : ∀ t ∈ Icc a b, HasDerivAt v (-(y ^ 2) * sin (z t)) t) :
    cos (z b) ≠ -1 := by
  have he := endpoints (g := fun t => v t ^ 2 / 2 - y ^ 2 * cos (z t)) hab (by
    intro t ht
    refine ((((g t ht).pow 2).div_const 2).sub
      ((h t ht).cos.const_mul (y ^ 2))).congr_deriv ?_
    ring)
  intro hc
  rw [hz, cos_zero, hc] at he
  have hs := pow_lt_pow_left₀ hv (abs_nonneg _) (by decide : 2 ≠ 0)
  rw [sq_abs] at hs
  nlinarith [sq_nonneg (v b)]

/-- Full velocity width of the trapped interval at the bottom of the well. -/
def width (y : ℝ) : ℝ := 2 * y - -(2 * y)

/-- Below crest energy is exactly the open interval used by the feedback law. -/
lemma below_iff {y : ℝ} (hy : 0 ≤ y) (v : ℝ) :
    v ^ 2 / 2 - y ^ 2 < y ^ 2 ↔ |v| < 2 * y := by
  rw [← sq_lt_sq₀ (abs_nonneg v) (by positivity : 0 ≤ 2 * y), sq_abs]
  constructor <;> intro h <;> nlinarith

/-!

## B. Competing closures

-/

variable {y : ℝ → ℝ} {g k : ℝ}

/-- Width feedback for the square root of wave amplitude. -/
def Feedback (g k : ℝ) (y : ℝ → ℝ) (t : ℝ) : Prop :=
  HasDerivAt y ((g - k * width (y t)) * y t / 2) t

/-- The amplitude itself has the original linear growth rate minus the trapped loss. -/
lemma amplitude {t : ℝ} (h : Feedback g k y t) :
    HasDerivAt (fun s => y s ^ 2) ((g - k * width (y t)) * y t ^ 2) t := by
  unfold Feedback at h
  exact (h.pow 2).congr_deriv (by ring)

/-- A family of positive solutions starting at or below saturation. -/
lemma seeded {c : ℝ} (hg : 0 < g) (hk : 0 < k) (hc : 0 ≤ c) (t : ℝ) :
    let f (s : ℝ) := 4 * k / g + c * exp (-(g / 2) * s)
    0 < (f t)⁻¹ ∧ Feedback g k (fun s => (f s)⁻¹) t := by
  intro f
  have hp : 0 < f t := by unfold f; positivity
  refine ⟨inv_pos.mpr hp, ?_⟩
  have hd : HasDerivAt f (c * (exp (-(g / 2) * t) * (-(g / 2) * 1))) t :=
    ((((hasDerivAt_id' t).const_mul (-(g / 2))).exp).const_mul c).const_add _
  unfold Feedback width
  refine (hd.inv hp.ne').congr_deriv ?_
  have he : c * exp (-(g / 2) * t) = f t - 4 * k / g := by unfold f; ring
  rw [← mul_assoc, he]
  field_simp
  ring

/-- Positive solutions relax exponentially in inverse square root amplitude. -/
lemma relaxation (hg : 0 < g) (hy : ∀ t ≥ 0, 0 < y t)
    (h : ∀ t ≥ 0, Feedback g k y t) {b : ℝ} (hb : 0 ≤ b) :
    (y b)⁻¹ - 4 * k / g = ((y 0)⁻¹ - 4 * k / g) * exp (-(g / 2) * b) := by
  have he := endpoints (g := fun t => ((y t)⁻¹ - 4 * k / g) * exp (g / 2 * t)) hb (by
    intro t ht
    have hp := hy t ht.1
    have hd := h t ht.1
    unfold Feedback width at hd
    refine ((((hd.inv hp.ne').sub_const (4 * k / g)).mul
      (((hasDerivAt_id' t).const_mul (g / 2)).exp))).congr_deriv ?_
    simp only [Pi.inv_apply]
    field_simp
    ring)
  rw [mul_zero, exp_zero, mul_one] at he
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, eq_div_iff (exp_pos _).ne']
  exact he

/-- The limiting amplitude is quadratic in linear growth for fixed feedback strength. -/
lemma saturation (hg : 0 < g) (hk : 0 < k) (hy : ∀ t ≥ 0, 0 < y t)
    (h : ∀ t ≥ 0, Feedback g k y t) :
    Tendsto (fun t => y t ^ 2) atTop (𝓝 ((g / (4 * k)) ^ 2)) := by
  have hd : Tendsto (fun t : ℝ => exp (-(g / 2) * t)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (by
      linarith : -(g / 2) < 0)).2 tendsto_id)
  have hl : Tendsto (fun t => (y t)⁻¹) atTop (𝓝 (4 * k / g)) := by
    have ht := (hd.const_mul ((y 0)⁻¹ - 4 * k / g)).add_const (4 * k / g)
    rw [mul_zero, zero_add] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (eq_sub_iff_add_eq.mp (relaxation hg hy h ht).symm)
  simpa only [inv_inv, inv_div] using (hl.inv₀ (by positivity)).pow 2

/-- With a persistent drive D balancing width times amplitude rate,
the amplitude cubed is quadratic in time, giving the two thirds growth law. -/
lemma driven {D b : ℝ} (hb : 0 ≤ b) (h : ∀ t ∈ Icc 0 b,
    ∃ v, HasDerivAt y v t ∧ width (y t) * (2 * y t * v) = D) :
    (y b ^ 2) ^ 3 = (y 0 ^ 3 + 3 * D * b / 8) ^ 2 := by
  have he := endpoints (g := fun t => y t ^ 3 - 3 * D / 8 * t) hb (by
    intro t ht
    obtain ⟨v, hv, hd⟩ := h t ht
    refine ((hv.pow 3).sub ((hasDerivAt_id' t).const_mul (3 * D / 8))).congr_deriv ?_
    unfold width at hd
    norm_num
    linarith)
  rw [show (y b ^ 2) ^ 3 = (y b ^ 3) ^ 2 by ring,
    show y b ^ 3 = y 0 ^ 3 + 3 * D * b / 8 by linarith]

end FluidDynamics.MirrorTrapping
