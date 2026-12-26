/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Linearized.EinsteinVacuum
public import PhyslibAlpha.Relativity.General.Metrics.Linearized.PlaneWaveCurvature

/-!
# Vacuum plane waves and the flatness criterion

A plane gravitational wave solves the vacuum equation for every C² profile.

## i. Overview

In the Ricci contraction the longitudinal terms cancel by null propagation.
The transverse terms cancel by tracelessness. Two transverse tidal components
already decide whether the entire linearized curvature vanishes at an event.

## ii. Key results

- `vacuum` supplies a solution of the library's linearized Einstein equation.
- `flat_iff` characterizes vanishing curvature, including zero amplitudes.

## iii. Table of contents

- A. Regularity and Ricci contraction
- B. Pointwise flatness

## iv. References

* Direct calculation for the plane waves defined in `Linearized.PlaneWave`.
-/

@[expose] public section

namespace GeneralRelativity.Metrics.Linearized.PlaneWave

open scoped SpaceTime

local notation "Idx" => Fin 1 ⊕ Fin 3
local notation "τ" => (Sum.inl 0 : Idx)
local notation "sp" => (Sum.inr : Fin 3 → Idx)

variable (W : PlaneWave)

/-!
## A. Regularity and Ricci contraction
-/

/-- Regularity needed to add or scale this solution with the existing vacuum API. -/
lemma perturbation_isC2At (h : ContDiff ℝ 2 W.profile) (x : SpaceTime 3) :
    W.perturbation.IsC2At x := by
  intro i j
  simp only [hComp_eq, phase]
  exact contDiffAt_const.mul (h.contDiffAt.comp x
    ((SpaceTime.contDiffAt_coord τ 2 x).sub (SpaceTime.contDiffAt_coord (sp 2) 2 x)))

/-- The contraction vanishes without imposing an equation on the profile. -/
lemma linearizedRicci_eq_zero (h : ContDiff ℝ 2 W.profile) (x : SpaceTime 3) (i j : Idx) :
    linearizedRicci W.perturbation x i j = 0 := by
  have ht (k : Idx) : W.polarization τ k = 0 := by simp [polarization]
  have hu (k : Idx) : W.polarization k τ = 0 := by simp [polarization]
  have hz (k : Idx) : W.polarization (sp 2) k = 0 := by simp [polarization]
  have hv (k : Idx) : W.polarization k (sp 2) = 0 := by simp [polarization]
  have hx : W.polarization (sp 0) (sp 0) = W.hPlus := by simp [polarization]
  have hy : W.polarization (sp 1) (sp 1) = -W.hPlus := by simp [polarization]
  simp [linearizedRicci, linearizedRiemann_eq W h, Fintype.sum_sum_type, Fin.sum_univ_one,
    Fin.sum_univ_three, ht, hu, hz, hv, hx, hy, waveCovector]
  ring

/-- A plane wave is a linearized vacuum solution. -/
lemma vacuum (h : ContDiff ℝ 2 W.profile) : linearizedEinsteinVacuum W.perturbation := by
  intro x i j
  simp [linearizedEinstein, linearizedRicciScalar, linearizedRicci_eq_zero W h]

/-!
## B. Pointwise flatness
-/

/-- The two polarization amplitudes and the second derivative are the only
possible sources of curvature. -/
lemma flat_iff (h : ContDiff ℝ 2 W.profile) (x : SpaceTime 3) :
    (∀ a b c e, linearizedRiemann W.perturbation x a b c e = 0) ↔
      (W.hPlus = 0 ∧ W.hCross = 0) ∨ deriv (deriv W.profile) (x τ - x (sp 2)) = 0 := by
  constructor
  · intro hf
    have hp := hf (sp 0) τ (sp 0) τ
    have hc := hf (sp 0) τ (sp 1) τ
    rw [tidal_eq W h] at hp hc
    by_cases hd : deriv (deriv W.profile) (x τ - x (sp 2)) = 0
    · exact Or.inr hd
    · simp [polarization, hd] at hp hc
      exact Or.inl ⟨hp, hc⟩
  · rintro (⟨hp, hc⟩ | hd) a b c e
    · simp [linearizedRiemann_eq W h, polarization, hp, hc]
    · rw [linearizedRiemann_eq W h, hd, mul_zero]

end GeneralRelativity.Metrics.Linearized.PlaneWave
