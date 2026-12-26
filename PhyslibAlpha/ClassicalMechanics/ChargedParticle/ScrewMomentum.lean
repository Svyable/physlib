/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.Energy
import PhyslibAlpha.SpaceAndTime.Time.Derivatives

/-!

# Screw momentum of a charged particle

A rigid motion of space gives a momentum balance along the full Lorentz trajectory.

## i. Overview

An infinitesimal rotation about a point combined with a translation gives a vector
field K. The mechanical momentum paired with K acquires a magnetic correction q ψ.
Differentiating gives an electric term and a term measuring the mismatch between
the flux gradient and K × B. The derivative of K contributes no power because the
rotation is skew. The result includes pure translation and pure rotation.

The flux need only be differentiable at the points visited. No guiding centre
approximation or small gyroradius assumption enters the calculation.

## ii. Key results

- `IsSolution.deriv_screwMomentum` gives both terms in the momentum balance.
- `IsSolution.screwMomentum_conserved` gives conservation under exact compensation.

## iii. Table of contents

- A. Rigid motion
- B. Charged particle momentum

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, for the Lorentz force.
  [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.ChargedParticle

open Time Space InnerProductSpace Electromagnetism Matrix

variable {S : ChargedParticle} {E : ElectricField} {B : MagneticField} {x : Time → Space}
  {ψ : Space → ℝ} (o : Space) (ω a : EuclideanSpace ℝ (Fin 3))

/-!

## A. Rigid motion

-/

/-- Generator of a rotation with axial vector `ω` about `o` plus a translation by `a`. -/
def screwField (y : Space) : EuclideanSpace ℝ (Fin 3) := ω ⨯ₑ₃ (y -ᵥ o) + a

private lemma differentiable_rotation {r : Time → EuclideanSpace ℝ (Fin 3)}
    (hr : Differentiable ℝ r) : Differentiable ℝ (fun t => ω ⨯ₑ₃ r t) := by
  apply Time.differentiable_euclid
  intro i
  fin_cases i <;> simp [cross_apply] <;> fun_prop

/-- Only the rotation contributes to the rate of change of the generator along a path. -/
lemma deriv_screwField (hx : Differentiable ℝ x) (t : Time) :
    ∂ₜ (fun s => screwField o ω a (x s)) t = ω ⨯ₑ₃ (∂ₜᵥ x t) := by
  have hr : Differentiable ℝ (fun s => x s -ᵥ o) := (Space.vsub_differentiable o).comp hx
  unfold screwField
  rw [Time.deriv_add _ (fun _ => a) (differentiable_rotation ω hr t) (differentiableAt_const _),
    Time.deriv_const, add_zero, ← Space.time_deriv_cross_commute hr,
    Time.deriv_eq, Time.derivVec_eq_fderiv_vsub x o t]

private lemma magnetic_pairing (v b u : EuclideanSpace ℝ (Fin 3)) :
    ⟪v ⨯ₑ₃ b, u⟫_ℝ = -⟪u ⨯ₑ₃ b, v⟫_ℝ := by
  cases v using WithLp.rec with | _ v =>
  cases b using WithLp.rec with | _ b =>
  cases u using WithLp.rec with | _ u =>
  change u ⬝ᵥ (v ⨯₃ b) = -(v ⬝ᵥ (u ⨯₃ b))
  rw [triple_product_permutation, ← cross_anticomm u b, dotProduct_neg]

/-!

## B. Charged particle momentum

-/

/-- Kinetic momentum paired with the generator plus the charge times a flux function. -/
def screwMomentum (S : ChargedParticle) (o : Space) (ω a : EuclideanSpace ℝ (Fin 3))
    (ψ : Space → ℝ) (y : Space) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ⟪S.momentum v, screwField o ω a y⟫_ℝ + S.charge * ψ y

/-- Electric forcing and the gradient mismatch give the exact momentum derivative. -/
lemma IsSolution.deriv_screwMomentum (h : S.IsSolution E B x) (t : Time)
    (hψ : DifferentiableAt ℝ ψ (x t)) :
    ∂ₜ (fun s => S.screwMomentum o ω a ψ (x s) (∂ₜᵥ x s)) t =
      S.charge * (⟪E t (x t), screwField o ω a (x t)⟫_ℝ +
        ⟪∇ ψ (x t) - screwField o ω a (x t) ⨯ₑ₃ B t (x t), ∂ₜᵥ x t⟫_ℝ) := by
  have hp : Differentiable ℝ (fun s => S.momentum (∂ₜᵥ x s)) :=
    h.differentiable_velocity.const_smul S.mass
  have hk : Differentiable ℝ (fun s => screwField o ω a (x s)) :=
    (differentiable_rotation ω ((Space.vsub_differentiable o).comp
      h.differentiable_position)).add_const a
  have hf : DifferentiableAt ℝ (fun s => S.potentialEnergy ψ (x s)) t :=
    (hψ.comp t (h.differentiable_position t)).const_mul S.charge
  change ∂ₜ (fun s => ⟪S.momentum (∂ₜᵥ x s), screwField o ω a (x s)⟫_ℝ +
    S.potentialEnergy ψ (x s)) t = _
  rw [Time.deriv_add _ _ (hp.inner ℝ hk t) hf, Time.deriv_inner (hp t) (hk t),
    h.equationOfMotion, deriv_screwField o ω a h.differentiable_position,
    S.deriv_potentialEnergy hψ h.differentiable_position]
  rw [lorentzForce, momentum, real_inner_smul_left, real_inner_smul_left,
    inner_add_left, magnetic_pairing, Space.inner_cross_self, inner_sub_left]
  ring

/-- If the electric force is transverse and the magnetic force is compensated by
the flux, screw momentum is conserved between any two times. -/
lemma IsSolution.screwMomentum_conserved (h : S.IsSolution E B x)
    (hψ : ∀ t, DifferentiableAt ℝ ψ (x t))
    (he : ∀ t, ⟪E t (x t), screwField o ω a (x t)⟫_ℝ = 0)
    (hb : ∀ t, ∇ ψ (x t) = screwField o ω a (x t) ⨯ₑ₃ B t (x t)) (t u : Time) :
    S.screwMomentum o ω a ψ (x t) (∂ₜᵥ x t) =
      S.screwMomentum o ω a ψ (x u) (∂ₜᵥ x u) := by
  have hp : Differentiable ℝ (fun s => S.momentum (∂ₜᵥ x s)) :=
    h.differentiable_velocity.const_smul S.mass
  have hk : Differentiable ℝ (fun s => screwField o ω a (x s)) :=
    (differentiable_rotation ω ((Space.vsub_differentiable o).comp
      h.differentiable_position)).add_const a
  refine Time.eq_of_deriv_eq_zero ((hp.inner ℝ hk).add
    (S.differentiable_potentialEnergy hψ h.differentiable_position)) (fun s => ?_) t u
  change ∂ₜ (fun r => S.screwMomentum o ω a ψ (x r) (∂ₜᵥ x r)) s = 0
  rw [h.deriv_screwMomentum o ω a s (hψ s), he, hb, sub_self, inner_zero_left, add_zero,
    mul_zero]

end ClassicalMechanics.ChargedParticle
