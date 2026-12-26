/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.ScrewMomentum
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!

# Loss of screw momentum in a magnetic field

A bound on the magnetic symmetry defect gives a finite-time exclusion test.

## i. Overview

Choose a candidate flux ψ and a generator K of rigid motion. In the absence
of an electric field the speed is constant, even in a time-dependent magnetic
field. The norm of ∇ψ − K × B therefore controls the change of screw momentum
with a coefficient determined by the charge and the initial speed.

At a proposed destination, kinetic momentum can account for only part of the
difference between the initial screw momentum and the magnetic contribution.
Any excess must accumulate during flight. The estimate applies in either
direction of time and needs a defect bound only between the observation times.

## ii. Key results

- `IsSolution.screwMomentum_sub_le` controls momentum loss on a time interval.
- `IsSolution.flux_gap_le` gives a necessary condition for reaching a point.

## iii. Table of contents

- A. Magnetic defect
- B. Finite-time bounds

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition,
  section 3.1, for kinetic energy in a magnetic field. [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.ChargedParticle

open Time Space InnerProductSpace Electromagnetism Matrix Set

variable {S : ChargedParticle} {B : MagneticField} {x : Time → Space}
  {ψ : Space → ℝ} {o : Space} {ω a : EuclideanSpace ℝ (Fin 3)} {δ : ℝ} {s t : Time}

/-!

## A. Magnetic defect

-/

/-- Mismatch in the flux gradient for a proposed rigid symmetry of a magnetic field. -/
def screwDefect (o : Space) (ω a : EuclideanSpace ℝ (Fin 3)) (ψ : Space → ℝ)
    (B : MagneticField) (t : Time) (y : Space) :=
  ∇ ψ y - screwField o ω a y ⨯ₑ₃ B t y

private lemma momentum_differentiable (h : S.IsSolution 0 B x)
    (hψ : DifferentiableAt ℝ ψ (x t)) :
    DifferentiableAt ℝ (fun r => S.screwMomentum o ω a ψ (x r) (∂ₜᵥ x r)) t := by
  have hc : ContDiff ℝ 1 (fun v : EuclideanSpace ℝ (Fin 3) => ω ⨯ₑ₃ v) :=
    Space.contDiff_cross contDiff_const contDiff_id
  have hk : Differentiable ℝ (fun r => screwField o ω a (x r)) :=
    ((hc.differentiable one_ne_zero).comp
      ((Space.vsub_differentiable o).comp h.differentiable_position)).add_const a
  have hp : Differentiable ℝ (fun r => S.momentum (∂ₜᵥ x r)) :=
    h.differentiable_velocity.const_smul S.mass
  exact (hp.inner ℝ hk t).add ((hψ.comp t (h.differentiable_position t)).const_mul S.charge)

/-!

## B. Finite-time bounds

-/

/-- The charge magnitude times the speed converts a magnetic defect into a rate bound. -/
lemma IsSolution.screwMomentum_sub_le (h : S.IsSolution 0 B x)
    (hψ : ∀ u, toRealCLE u ∈ uIcc (toRealCLE s) (toRealCLE t) → DifferentiableAt ℝ ψ (x u))
    (hd : ∀ u, toRealCLE u ∈ uIcc (toRealCLE s) (toRealCLE t) →
      ‖screwDefect o ω a ψ B u (x u)‖ ≤ δ) :
    |S.screwMomentum o ω a ψ (x t) (∂ₜᵥ x t) - S.screwMomentum o ω a ψ (x s) (∂ₜᵥ x s)| ≤
      |S.charge| * (δ * ‖∂ₜᵥ x s‖) * |toRealCLE t - toRealCLE s| := by
  let p := fun r => S.screwMomentum o ω a ψ (x r) (∂ₜᵥ x r)
  let I := uIcc (toRealCLE s) (toRealCLE t)
  have hf (r : ℝ) (hr : r ∈ I) : DifferentiableAt ℝ ψ (x (toRealCLE.symm r)) :=
    hψ _ (by rwa [ContinuousLinearEquiv.apply_symm_apply])
  have hp (r : ℝ) (hr : r ∈ I) : HasDerivWithinAt (fun z => p (toRealCLE.symm z))
      (∂ₜ p (toRealCLE.symm r)) I r :=
    (Time.hasDerivAt_comp_toRealCLE_symm p r (momentum_differentiable h
      (hf r hr))).hasDerivWithinAt
  have hb (r : ℝ) (hr : r ∈ I) :
      ‖∂ₜ p (toRealCLE.symm r)‖ ≤ |S.charge| * (δ * ‖∂ₜᵥ x s‖) := by
    have hu := hd (toRealCLE.symm r) (by rwa [ContinuousLinearEquiv.apply_symm_apply])
    dsimp only [p]
    rw [h.deriv_screwMomentum o ω a _ (hf r hr), Pi.zero_apply, Pi.zero_apply,
      inner_zero_left, zero_add, Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _)
    rw [h.norm_velocity_conserved (toRealCLE.symm r) s]
    exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
  have hc : Convex ℝ I := convex_uIcc (𝕜 := ℝ) _ _
  have he := hc.norm_image_sub_le_of_norm_hasDerivWithin_le hp hb left_mem_uIcc right_mem_uIcc
  simp only [ContinuousLinearEquiv.symm_apply_apply, Real.norm_eq_abs] at he
  exact he

/-- At any visited point the initial momentum must lie in the enlarged flux interval. -/
lemma IsSolution.flux_gap_le (h : S.IsSolution 0 B x)
    (hψ : ∀ u, toRealCLE u ∈ uIcc (toRealCLE s) (toRealCLE t) → DifferentiableAt ℝ ψ (x u))
    (hd : ∀ u, toRealCLE u ∈ uIcc (toRealCLE s) (toRealCLE t) →
      ‖screwDefect o ω a ψ B u (x u)‖ ≤ δ) :
    |S.screwMomentum o ω a ψ (x s) (∂ₜᵥ x s) - S.charge * ψ (x t)| ≤
      S.mass * ‖∂ₜᵥ x s‖ * ‖screwField o ω a (x t)‖ +
        |S.charge| * (δ * ‖∂ₜᵥ x s‖) * |toRealCLE t - toRealCLE s| := by
  have hb := h.screwMomentum_sub_le hψ hd
  have hm := abs_real_inner_le_norm (S.momentum (∂ₜᵥ x t)) (screwField o ω a (x t))
  rw [momentum, norm_smul, Real.norm_eq_abs, abs_of_pos S.mass_pos,
    h.norm_velocity_conserved t s] at hm
  rw [screwMomentum, momentum] at hb
  rw [abs_le] at hb hm ⊢
  constructor <;> linarith only [hb.1, hb.2, hm.1, hm.2]

end ClassicalMechanics.ChargedParticle
