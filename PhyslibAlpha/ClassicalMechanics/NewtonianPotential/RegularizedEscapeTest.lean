/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ClassicalMechanics.NewtonianPotential.RegularizedEscape

/-! # Boundary tests for the finite-horizon energy certificate -/

@[expose] public noncomputable section

open scoped BigOperators

namespace ClassicalMechanics.PointParticle.RegularizedEscape

/-- Sharp speed cap when a single unit mass uses all kinetic-energy allowance. -/
theorem sharp_speed_fixture (c : ℝ) (hc : 0 ≤ c) :
    (∑ _i : Fin 1, (1 : ℝ) * ‖c‖^2 / 2) = c^2/2 ∧
    ‖c‖ = speedCap (c^2/2) 0 1 := by
  have he : 2 * (c^2/2 - 0) / 1 = c^2 := by ring
  constructor
  · simp [Real.norm_eq_abs, abs_of_nonneg hc]
  · rw [speedCap, he, Real.sqrt_sq hc, Real.norm_eq_abs, abs_of_nonneg hc]

/-- Constant nonnegative scalar speed attains the kinematic displacement bound. -/
theorem sharp_displacement_fixture (c t : ℝ) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    ‖c*t - c*0‖ = t * speedCap (c^2/2) 0 1 := by
  rw [Real.norm_eq_abs, mul_zero, sub_zero, abs_of_nonneg (mul_nonneg hc ht),
    ← (sharp_speed_fixture c hc).2]
  rw [Real.norm_eq_abs, abs_of_nonneg hc]
  ring

/-- Point-core cancellation: at fixed total energy zero the singular attractive
pair potential allows arbitrarily large scalar kinetic speed. This is a family
of instantaneous algebraic states, not a trajectory or explosion construction. -/
theorem point_core_unbounded_speed (B : ℝ) :
    ∃ v r : ℝ, B < v ∧ 0 < r ∧ v^2/2 - 1/r = 0 := by
  let v := max B 0 + 1
  have hv : 0 < v := by dsimp [v]; linarith [le_max_right B 0]
  have hB : B < v := by dsimp [v]; linarith [le_max_left B 0]
  refine ⟨v, 2/v^2, hB, by positivity, ?_⟩
  field_simp [hv.ne']; ring

end ClassicalMechanics.PointParticle.RegularizedEscape
