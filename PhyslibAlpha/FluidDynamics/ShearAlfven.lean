/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Energy transport by shear Alfvén waves

The two directions of propagation in a uniform plasma carry independent energy densities.

## i. Overview

Consider a single transverse polarization in linear ideal magnetohydrodynamics.
Use coordinates `(t, x)` with `x` along the uniform background field. Write `u` for the
velocity perturbation and `b` for the magnetic perturbation in velocity units, obtained
by dividing by the square root of the permeability times the mass density. The constant
Alfvén speed is `a`. We start from the reduced momentum and induction equations
`∂ₜ u = a ∂ₓ b` and `∂ₜ b = a ∂ₓ u`.

For either sign `σ`, the Elsässer variable `u - σ b` travels at speed `σ a`.
Its square divided by four is the contribution to the energy per unit mass from
that direction. A wave with energy in both directions has strictly smaller absolute
flux than a wave of the same energy moving in one direction, provided `a > 0`.

## ii. Key results

- `IsSolution.elsasser_eq` recovers either amplitude from its initial value.
- `IsSolution.energy_eq` determines the energy from two points on the initial line.
- `flux_eq_iff` characterizes saturation of the directional energy flux bound.

## iii. Table of contents

- A. Propagation along the field
- B. Directional energy and flux

## iv. References

* H. Goedbloed, R. Keppens and S. Poedts, Magnetohydrodynamics of Laboratory and
  Astrophysical Plasmas. [ref: goedbloed_keppens_poedts_2019]
-/

@[expose] public section

namespace FluidDynamics.ShearAlfven

/-!

## A. Propagation along the field

-/

/-- The one-dimensional shear equations for a differentiable pair of perturbations. -/
structure IsSolution (a : ℝ) (u b : ℝ × ℝ → ℝ) : Prop where
  /-- Joint differentiability of the velocity perturbation. -/
  velocity : Differentiable ℝ u
  /-- Joint differentiability of the magnetic perturbation. -/
  magnetic : Differentiable ℝ b
  /-- Magnetic tension accelerates the fluid. -/
  momentum : ∀ p, fderiv ℝ u p (1, 0) = a * fderiv ℝ b p (0, 1)
  /-- Velocity shear stretches the background field. -/
  induction : ∀ p, fderiv ℝ b p (1, 0) = a * fderiv ℝ u p (0, 1)

variable {a σ : ℝ} {u b : ℝ × ℝ → ℝ}

/-- The directional derivative of the corresponding Elsässer variable vanishes. -/
lemma IsSolution.directional_eq_zero (h : IsSolution a u b) (hσ : σ ^ 2 = 1) (p : ℝ × ℝ) :
    fderiv ℝ u p (1, σ * a) - σ * fderiv ℝ b p (1, σ * a) = 0 := by
  have hv : ((1, σ * a) : ℝ × ℝ) = (1, 0) + (σ * a) • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  rw [hv, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    h.momentum, h.induction]
  linear_combination -a * fderiv ℝ b p (0, 1) * hσ

/-- The amplitude at an event is its initial value at the foot of the characteristic. -/
lemma IsSolution.elsasser_eq (h : IsSolution a u b) (hσ : σ ^ 2 = 1) (t x : ℝ) :
    u (t, x) - σ * b (t, x) =
      u (0, x - σ * a * t) - σ * b (0, x - σ * a * t) := by
  let r : ℝ → ℝ × ℝ := fun s => (s, x - σ * a * t + σ * a * s)
  let z : ℝ → ℝ := fun s => u (r s) - σ * b (r s)
  have hz (s : ℝ) : HasDerivAt z 0 s := by
    have hr : HasDerivAt r (1, σ * a) s :=
      (hasDerivAt_id' s).prodMk ((hasDerivAt_const_mul (σ * a)).const_add (x - σ * a * t))
    have hu := (h.velocity (r s)).hasFDerivAt.comp_hasDerivAt s hr
    have hb := (h.magnetic (r s)).hasFDerivAt.comp_hasDerivAt s hr
    rw [← h.directional_eq_zero hσ (r s)]
    exact hu.sub (hb.const_mul σ)
  have he := is_const_of_deriv_eq_zero (f := z) (fun s => (hz s).differentiableAt)
    (fun s => (hz s).deriv) t 0
  simpa [z, r] using he

/-!

## B. Directional energy and flux

-/

/-- Kinetic plus magnetic perturbation energy per unit mass. -/
noncomputable def energy (v w : ℝ) : ℝ := (v ^ 2 + w ^ 2) / 2

/-- Signed energy flux along the field divided by the equilibrium mass density. -/
noncomputable def flux (a v w : ℝ) : ℝ := -a * v * w

/-- The right and left moving contributions to energy come from opposite initial points. -/
lemma IsSolution.energy_eq (h : IsSolution a u b) (t x : ℝ) :
    energy (u (t, x)) (b (t, x)) =
      (u (0, x - a * t) - b (0, x - a * t)) ^ 2 / 4 +
      (u (0, x + a * t) + b (0, x + a * t)) ^ 2 / 4 := by
  have hr := h.elsasser_eq (σ := 1) (by simp) t x
  have hl := h.elsasser_eq (σ := -1) (by simp) t x
  simp only [one_mul, neg_mul, sub_neg_eq_add] at hr hl
  rw [← hr, ← hl]
  unfold energy
  ring

/-- The gap to maximal flux in direction `σ` measures the opposite component. -/
lemma flux_gap (hσ : σ ^ 2 = 1) (a v w : ℝ) :
    a * energy v w - σ * flux a v w = a * (v + σ * w) ^ 2 / 2 := by
  unfold energy flux
  linear_combination -a * w ^ 2 / 2 * hσ

/-- The flux in either direction is bounded by the Alfvén speed times the energy. -/
lemma flux_le (ha : 0 ≤ a) (hσ : σ ^ 2 = 1) (v w : ℝ) :
    σ * flux a v w ≤ a * energy v w := by
  rw [← sub_nonneg, flux_gap hσ]
  exact div_nonneg (mul_nonneg ha (sq_nonneg _)) (by norm_num)

/-- At positive speed the bound is attained exactly when the other component vanishes. -/
lemma flux_eq_iff (ha : 0 < a) (hσ : σ ^ 2 = 1) (v w : ℝ) :
    σ * flux a v w = a * energy v w ↔ v + σ * w = 0 := by
  rw [eq_comm, ← sub_eq_zero, flux_gap hσ]
  simp [ha.ne']

end FluidDynamics.ShearAlfven
