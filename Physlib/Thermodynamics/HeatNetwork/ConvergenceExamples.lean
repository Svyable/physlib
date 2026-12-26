/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.Thermodynamics.HeatNetwork.Convergence
public import Physlib.Thermodynamics.HeatNetwork.Examples

/-!
# Sharpness of the heat-network gap certificate

## i. Overview

Two equally coupled bodies attain the exponential rate, whereas isolated bodies admit no
positive gap.

## ii. Key results

- `coupled_hasGap`: the unit-capacity, unit-conductance pair has gap two.
- `coupled_exact_decay`: the exponential estimate is attained.
- `isolated_not_hasGap`: a positive gap is impossible for the isolated pair.

## iii. Table of contents

- A. Sharp two-body decay
- B. Isolated pair

## iv. References

The finite heat-balance examples are in `Physlib.Thermodynamics.HeatNetwork.Examples`.
-/

@[expose] public section

namespace Thermodynamics.HeatNetwork.Examples

noncomputable section

/-! ## A. Sharp two-body decay -/

/-- The coupled two-body Rayleigh inequality has gap two. -/
lemma coupled_hasGap : coupled.HasGap 2 := by
  intro T hT
  norm_num [heat, coupled, Fintype.sum_bool] at hT
  norm_num [deviation, dissipation, coupled, Fintype.sum_bool]
  nlinarith

/-- The explicit two-body exponential-temperature trajectory. -/
def exponentialTrajectory (t : ℝ) (i : Bool) : ℝ :=
  if i then 2 + Real.exp (-2 * t) else 2 - Real.exp (-2 * t)

/-- The derivative of the explicit trajectory. -/
def exponentialRate (t : ℝ) (i : Bool) : ℝ :=
  if i then -2 * Real.exp (-2 * t) else 2 * Real.exp (-2 * t)

/-- The explicit exponential trajectory satisfies the balance law at every real time. -/
lemma exponential_heatBalance (t : ℝ) :
    coupled.IsHeatBalanceAt exponentialTrajectory (exponentialRate t) t := by
  have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s))
      (Real.exp (-2 * t) * (-2)) t := by
    simpa only [id_eq, Function.comp_def, mul_one] using
      (Real.hasDerivAt_exp (-2 * t)).comp t ((hasDerivAt_id t).const_mul (-2))
  constructor
  · intro i
    cases i
    · change HasDerivAt (fun s ↦ 2 - Real.exp (-2 * s)) (2 * Real.exp (-2 * t)) t
      convert he.const_sub 2 using 1
      ring
    · change HasDerivAt (fun s ↦ 2 + Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t
      convert he.const_add 2 using 1
      ring
  · intro i
    cases i <;> simp [inflow, coupled, exponentialTrajectory, exponentialRate]
      <;> ring

/-- The gap-two exponential upper bound is attained by the explicit trajectory. -/
lemma coupled_exact_decay (t : ℝ) :
    coupled.deviation (coupled.mean (exponentialTrajectory 0)) (exponentialTrajectory t) =
      Real.exp (-(2 * 2 * t)) *
        coupled.deviation (coupled.mean (exponentialTrajectory 0)) (exponentialTrajectory 0) := by
  have hm : coupled.mean (exponentialTrajectory 0) = 2 := by
    norm_num [mean, heat, coupled, exponentialTrajectory, Fintype.sum_bool]
  have hE (s : ℝ) : coupled.deviation 2 (exponentialTrajectory s) = Real.exp (-2 * s) ^ 2 := by
    norm_num [deviation, coupled, exponentialTrajectory, Fintype.sum_bool]
    ring
  rw [hm, hE, hE]
  norm_num
  rw [← Real.exp_natCast_mul]
  congr 1
  ring

/-! ## B. Isolated pair -/

/-- Isolating both bodies rules out every positive Rayleigh gap. -/
lemma isolated_not_hasGap {gap : ℝ} (hgap : 0 < gap) : ¬ isolated.HasGap gap := by
  intro h
  let T : Bool → ℝ := fun i ↦ if i then 1 else -1
  have hT : isolated.heat T = 0 := by
    norm_num [heat, isolated, T, Fintype.sum_bool]
  have hz := h T hT
  norm_num [deviation, dissipation, isolated, T, Fintype.sum_bool] at hz
  linarith

end

end Thermodynamics.HeatNetwork.Examples
