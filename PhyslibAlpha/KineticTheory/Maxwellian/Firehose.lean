/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.KineticTheory.Maxwellian.BiMaxwellian

/-!

# The parallel firehose instability

A sharp growth criterion for a transverse mode in a plasma with anisotropic pressure.

## i. Overview

Take the magnetic field along the third axis and measure the perpendicular pressure along
the first axis. In the linear Chew–Goldberger–Low fluid model, the excess of parallel over
perpendicular pressure opposes the magnetic tension. We take the parallel shear dispersion
relation as input, with magnetic pressure `pB` equal to half the magnetic tension and mass
density `ρ`. A real positive growth rate corresponds to an exponentially growing mode.

We test for growth faster than a prescribed rate, then use the moments of a bi-Maxwellian
to express the onset in terms of the temperature difference. This is a fluid criterion.
It does not account for finite ion gyroradius effects.

## ii. Key results

- `exists_firehoseGrowth_iff` gives the exact pressure test for growth above a given rate.
- `exists_firehoseGrowth_biMaxwellian_iff` gives the threshold in temperature variables.

## iii. Table of contents

- A. The parallel dispersion relation
- B. The temperature threshold

## iv. References

* P. Hunana et al., An introductory guide to fluid models with anisotropic temperatures,
  Part 1, pp. 37–38, especially equation (3.82). [ref: hunana2019cgl]
-/

@[expose] public section

namespace KineticTheory.VelocityDistribution

/-!

## A. The parallel dispersion relation

-/

/-- The parallel shear dispersion relation at imaginary frequency `i γ` and wave number `k`.
The equilibrium pressure tensor `P` is expressed in field-aligned coordinates. -/
def FirehoseGrowth (P : Matrix (Fin 3) (Fin 3) ℝ) (pB ρ k γ : ℝ) : Prop :=
  ρ * γ ^ 2 = k ^ 2 * (P 2 2 - P 0 0 - 2 * pB)

/-- A mode grows faster than `r ≥ 0` exactly when its pressure drive exceeds `ρ r²`
after multiplication by the squared wave number. This also covers the uniform mode. -/
lemma exists_firehoseGrowth_iff (P : Matrix (Fin 3) (Fin 3) ℝ) (pB k : ℝ)
    {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 ≤ r) :
    (∃ γ, r < γ ∧ FirehoseGrowth P pB ρ k γ) ↔
      ρ * r ^ 2 < k ^ 2 * (P 2 2 - P 0 0 - 2 * pB) := by
  constructor
  · rintro ⟨γ, hγ, heq⟩
    unfold FirehoseGrowth at heq
    rw [← heq]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hγ hr (by decide : 2 ≠ 0)) hρ
  · intro h
    let d := k ^ 2 * (P 2 2 - P 0 0 - 2 * pB)
    have hd : r ^ 2 < d / ρ := (lt_div_iff₀' hρ).mpr h
    refine ⟨Real.sqrt (d / ρ), (Real.lt_sqrt hr).mpr hd, ?_⟩
    unfold FirehoseGrowth
    rw [Real.sq_sqrt ((sq_nonneg r).trans hd.le), mul_div_cancel₀ _ hρ.ne']

/-!

## B. The temperature threshold

-/

/-- At every nonzero parallel wave number, the bi-Maxwellian admits positive growth
precisely when the temperature anisotropy supplies more than twice the magnetic pressure.
Equality excludes positive growth. -/
lemma exists_firehoseGrowth_biMaxwellian_iff {m n ρ k : ℝ} (hm : 0 < m)
    (kB : BoltzmannConstant) {Tperp Tpar : Temperature} (hperp : 0 < (Tperp : ℝ))
    (hpar : 0 < (Tpar : ℝ)) (hn : 0 < n) (u : EuclideanSpace ℝ (Fin 3))
    (pB : ℝ) (hρ : 0 < ρ) (hk : k ≠ 0) :
    (∃ γ, 0 < γ ∧ FirehoseGrowth
      (pressureTensor (biMaxwellian m kB Tperp Tpar n u) m) pB ρ k γ) ↔
      2 * pB < n * (kB * ((Tpar : ℝ) - (Tperp : ℝ))) := by
  rw [exists_firehoseGrowth_iff _ _ _ hρ le_rfl,
    pressureTensor_biMaxwellian hm kB hperp hpar hn.ne', zero_pow (by decide : 2 ≠ 0),
    mul_zero, mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hk), sub_pos,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_sub]

end KineticTheory.VelocityDistribution
