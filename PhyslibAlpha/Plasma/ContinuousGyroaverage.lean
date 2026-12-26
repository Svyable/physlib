/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.GradientDrift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Continuous gyroaveraging of the centre velocity

Exact quadrature for a quadratic observable on a frozen gyro-orbit.

## i. Overview

Split the integral into four arcs and translate to a common interval.
The four samples of a quadratic turning term have a constant sum for
any choice of the initial angle. This gives the normalized integral
without any assumption on the pitch or a nonzero perpendicular speed.

## ii. Key results

- `turn_integral` integrates a quadratic cross product over the entire circle.
- `integrated_drift` identifies its transverse part with the two magnetic drifts.

## iii. Table of contents

- A. Quadratic quadrature
- B. Magnetic drift

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics.
  [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public noncomputable section

namespace Plasma.Gyro

open Matrix Real intervalIntegral MeasureTheory

/-!

## A. Quadratic quadrature

-/

private lemma four_arcs (F : ℝ → Vec) (hf : Continuous F) (a : ℝ) (M : Vec)
    (hm : ∀ t, F t + F (t + a) + F (t + (a + a)) + F (t + (a + a + a)) = (4 : ℝ) • M) :
    (∫ t in (0 : ℝ)..(4 * a), F t) = (4 * a) • M := by
  have hc (c : ℝ) : Continuous (fun t => F (t + c)) :=
    hf.comp (continuous_id.add continuous_const)
  have hi := intervalIntegral.integral_congr (μ := volume) (a := (0 : ℝ)) (b := a)
    (f := fun t => F t + F (t + a) + F (t + (a + a)) + F (t + (a + a + a)))
    (g := fun _ => (4 : ℝ) • M) (fun t _ => hm t)
  have h2 : Continuous (fun t => F t + F (t + a)) := hf.add (hc a)
  have h3 : Continuous (fun t => F t + F (t + a) + F (t + (a + a))) := h2.add (hc _)
  rw [integral_add (h3.intervalIntegrable _ _) ((hc (a + a + a)).intervalIntegrable _ _),
    integral_add (h2.intervalIntegrable _ _) ((hc (a + a)).intervalIntegrable _ _),
    integral_add (hf.intervalIntegrable _ _) ((hc a).intervalIntegrable _ _),
    integral_comp_add_right, integral_comp_add_right, integral_comp_add_right,
    zero_add, zero_add, zero_add, ← add_assoc a a a, ← add_assoc a (a + a) a,
    ← add_assoc a a a, intervalIntegral.integral_const, sub_zero, smul_smul] at hi
  rw [integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    show a + a + a + a = 4 * a by ring, mul_comm a 4] at hi
  exact hi

/-- Parametrization with fixed parallel part and two transverse axes. -/
def phaseVelocity (a p j : Vec) (t : ℝ) : Vec := a + (cos t • p + sin t • j)

private lemma rotate_mean (D : Vec →L[ℝ] Vec) (a p j : Vec) (t : ℝ) :
    quarterMean (fun w => w ⨯₃ D w) a (cos t • p + sin t • j) (-sin t • p + cos t • j) =
      quarterMean (fun w => w ⨯₃ D w) a p j := by
  rw [mean_turn, mean_turn]
  have hs : (cos t • p + sin t • j) ⨯₃ D (cos t • p + sin t • j) +
      (-sin t • p + cos t • j) ⨯₃ D (-sin t • p + cos t • j) =
      (sin t ^ 2 + cos t ^ 2) • (p ⨯₃ D p + j ⨯₃ D j) := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    module
  rw [hs, sin_sq_add_cos_sq, one_smul]

/-- Full angular average, including for degenerate transverse axes. -/
lemma turn_integral (D : Vec →L[ℝ] Vec) (a p j : Vec) :
    (2 * π)⁻¹ • (∫ t in (0 : ℝ)..(2 * π),
      phaseVelocity a p j t ⨯₃ D (phaseVelocity a p j t)) =
      quarterMean (fun w => w ⨯₃ D w) a p j := by
  let F := fun w : Vec => w ⨯₃ D w
  have hc : Continuous F := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [F, cross_apply] <;> fun_prop
  have hv : Continuous (phaseVelocity a p j) :=
    continuous_const.add ((continuous_cos.smul continuous_const).add
      (continuous_sin.smul continuous_const))
  have he : (∫ t in (0 : ℝ)..(2 * π), F (phaseVelocity a p j t)) =
      (2 * π) • quarterMean F a p j := by
    rw [show 2 * π = 4 * (π / 2) by ring]
    refine four_arcs _ (hc.comp hv) _ _ (fun t => ?_)
    change F (phaseVelocity a p j t) + F (phaseVelocity a p j (t + π / 2)) +
      F (phaseVelocity a p j (t + (π / 2 + π / 2))) +
      F (phaseVelocity a p j (t + (π / 2 + π / 2 + π / 2))) = _
    rw [← rotate_mean D a p j t, quarterMean, smul_smul,
      show (4 : ℝ) * (1 / 4) = 1 by norm_num, one_smul]
    simp only [phaseVelocity, ← add_assoc t, cos_add_pi_div_two, sin_add_pi_div_two,
      neg_neg, neg_smul, sub_eq_add_neg, neg_add]
    abel
  exact (congrArg (fun r : Vec => (2 * π)⁻¹ • r) he).trans
    (inv_smul_smul₀ (by positivity : 2 * π ≠ 0) _)

/-!

## B. Magnetic drift

-/

/-- Continuous gyroaverage of the transverse turning velocity in a nonuniform field. -/
lemma integrated_drift {b : Vec → Vec} {k : Vec → ℝ} {z p : Vec}
    (hb : DifferentiableAt ℝ b z) (hk : DifferentiableAt ℝ k z)
    (hd : b z ⬝ᵥ b z = 1) (hp : p ⬝ᵥ b z = 0)
    (hn : ∀ u, b z ⬝ᵥ fderiv ℝ b z u = 0) (g : Vec)
    (hg : ∀ w, fderiv ℝ k z w = -(k z ^ 2) * (w ⬝ᵥ g)) (u : Vec) :
    let w := phaseVelocity (along (b z) u) p (p ⨯₃ b z)
    b z ⨯₃ ((2 * π)⁻¹ • (∫ t in (0 : ℝ)..(2 * π),
      w t ⨯₃ fderiv ℝ (weight b k) z (w t))) =
      b z ⨯₃ (bend b k z u + gradB (b z) g (k z) (p ⬝ᵥ p / 2)) := by
  dsimp only
  rw [turn_integral, gyroaverage_drift hb hk hd hp hn g hg]

end Plasma.Gyro
