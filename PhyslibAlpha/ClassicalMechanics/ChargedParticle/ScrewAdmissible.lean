/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.ScrewMomentum
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!

# Energy and screw momentum barriers

Conservation of two quantities can exclude an entire surface from a particle trajectory.

## i. Overview

At a fixed point and conserved screw momentum P, the least kinetic energy
is attained by velocity parallel to the symmetry generator K when K is nonzero.
The test uses no division, so it also works on a rotation axis. There the momentum
must equal the magnetic contribution, and zero velocity minimizes the energy.

The local test is exact for the existence of a velocity within an energy budget.
It does not assert that a trajectory reaches every locally admissible point.
If a continuous spatial observable starts below a level and the entire level
fails the test, a solution cannot cross it in either time direction.

## ii. Key results

- `exists_velocity_iff_screwAdmissible` eliminates velocity from the two constraints.
- `IsSolution.lt_of_not_screwAdmissible` proves confinement using a single excluded level.

## iii. Table of contents

- A. Velocity elimination
- B. Excluded levels

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition,
  section 3.9.1, for particle energy in static fields. [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.ChargedParticle

open Time Space InnerProductSpace Electromagnetism Matrix

variable {S : ChargedParticle} {φ ψ : Space → ℝ} {o : Space}
  {ω a : EuclideanSpace ℝ (Fin 3)} {P H : ℝ}

/-!

## A. Velocity elimination

-/

/-- Admissibility at fixed screw momentum and bounded energy, including zeros of the
generator. Both constraints are needed on a rotation axis. -/
def ScrewAdmissible (S : ChargedParticle) (o : Space) (ω a : EuclideanSpace ℝ (Fin 3))
    (φ ψ : Space → ℝ) (P H : ℝ) (y : Space) : Prop :=
  S.potentialEnergy φ y ≤ H ∧
    (P - S.charge * ψ y) ^ 2 ≤
      2 * S.mass * (H - S.potentialEnergy φ y) * ‖screwField o ω a y‖ ^ 2

private lemma momentum_bound (S : ChargedParticle) (v k : EuclideanSpace ℝ (Fin 3)) :
    ⟪S.momentum v, k⟫_ℝ ^ 2 ≤ 2 * S.mass * S.kineticEnergy v * ‖k‖ ^ 2 := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v k) 2
  rw [sq_abs, mul_pow] at hs
  rw [momentum, real_inner_smul_left, mul_pow, kineticEnergy]
  exact (mul_le_mul_of_nonneg_left hs (sq_nonneg S.mass)).trans_eq (by ring)

/-- At any point the test is equivalent to existence of a velocity with the prescribed
momentum whose total energy is at most the budget. -/
lemma exists_velocity_iff_screwAdmissible {y : Space} :
    (∃ v, S.screwMomentum o ω a ψ y v = P ∧ S.energy φ y v ≤ H) ↔
      S.ScrewAdmissible o ω a φ ψ P H y := by
  have hm := S.mass_pos
  let k := screwField o ω a y
  constructor
  · rintro ⟨v, rfl, hv⟩
    rw [energy] at hv
    refine ⟨by linarith [S.kineticEnergy_nonneg v], ?_⟩
    rw [screwMomentum, add_sub_cancel_right]
    refine (momentum_bound S v k).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_sub_iff_add_le.mpr hv) (by positivity : 0 ≤ 2 * S.mass)) (sq_nonneg _)
  · rintro ⟨hu, hp⟩
    change (P - S.charge * ψ y) ^ 2 ≤ 2 * S.mass * (H - S.potentialEnergy φ y) * ‖k‖ ^ 2 at hp
    by_cases hk : k = 0
    · rw [hk, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at hp
      have hz : P - S.charge * ψ y = 0 :=
        sq_eq_zero_iff.mp (le_antisymm hp (sq_nonneg _))
      refine ⟨0, ?_, ?_⟩
      · rw [screwMomentum, momentum, smul_zero, inner_zero_left, zero_add]
        exact (sub_eq_zero.mp hz).symm
      · simpa [energy, kineticEnergy] using hu
    · have hn := norm_pos_iff.mpr hk
      refine ⟨((P - S.charge * ψ y) / (S.mass * ‖k‖ ^ 2)) • k, ?_, ?_⟩
      · unfold screwMomentum momentum
        change ⟪S.mass • ((_ : ℝ) • k), k⟫_ℝ + S.charge * ψ y = P
        rw [real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        field_simp
        ring
      · rw [energy, ← le_sub_iff_add_le, kineticEnergy, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs]
        field_simp
        linarith

/-!

## B. Excluded levels

-/

/-- An excluded level confines a particle for the entire lifetime of the solution.
The hypothesis on the level involves only positions and the two initial invariants. -/
lemma IsSolution.lt_of_not_screwAdmissible {B : MagneticField} {x : Time → Space}
    (h : S.IsSolution (fun _ => -∇ φ) B x)
    (hφ : ∀ t, DifferentiableAt ℝ φ (x t)) (hψ : ∀ t, DifferentiableAt ℝ ψ (x t))
    (he : ∀ t, ⟪∇ φ (x t), screwField o ω a (x t)⟫_ℝ = 0)
    (hb : ∀ t, ∇ ψ (x t) = screwField o ω a (x t) ⨯ₑ₃ B t (x t))
    {ρ : Space → ℝ} (hρ : Continuous ρ) {R : ℝ} {s : Time} (hi : ρ (x s) < R)
    (hw : ∀ y, ρ y = R → ¬S.ScrewAdmissible o ω a φ ψ
      (S.screwMomentum o ω a ψ (x s) (∂ₜᵥ x s)) (S.energy φ (x s) (∂ₜᵥ x s)) y)
    (t : Time) : ρ (x t) < R := by
  by_contra! ht
  obtain ⟨r, hr⟩ := intermediate_value_univ s t
    (hρ.comp h.differentiable_position.continuous)
    (show R ∈ Set.Icc (ρ (x s)) (ρ (x t)) from ⟨hi.le, ht⟩)
  apply hw (x r) hr
  refine exists_velocity_iff_screwAdmissible.mp ⟨∂ₜᵥ x r, ?_, (h.energy_conserved hφ r s).le⟩
  exact h.screwMomentum_conserved o ω a hψ
    (fun u => by rw [Pi.neg_apply, inner_neg_left, he, neg_zero]) hb r s

end ClassicalMechanics.ChargedParticle
