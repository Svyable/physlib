/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.Thermodynamics.HeatNetwork
public import Mathlib.Data.Fintype.BigOperators

/-!
# Two-body and disconnected heat networks

## i. Overview

The examples check the exact factor in the quadratic dissipation and the need for connected
support to force equality of all temperatures.

## ii. Key results

- `coupled_derivative`: the exact rate for two conducting bodies.
- `isolated_control`: zero dissipation with different temperatures is possible.

## iii. Table of contents

- A. Two coupled bodies
- B. Two isolated bodies

## iv. References

The finite heat-balance identity in `Physlib.Thermodynamics.HeatNetwork`.
-/

@[expose] public section

namespace Thermodynamics.HeatNetwork.Examples

noncomputable section

/-! ## A. Two coupled bodies -/

/-- Two bodies of unit heat capacity coupled by unit conductance. -/
def coupled : HeatNetwork Bool where
  capacity := fun _ ↦ 1
  conductance := fun i j ↦ if i = j then 0 else 1
  capacity_pos := fun _ ↦ by norm_num
  conductance_nonneg := by
    intro i j
    split_ifs <;> norm_num
  conductance_symm := by
    intro i j
    simp [eq_comm]

/-- Initial temperatures are 1 and 3, with heat inflow 2 and -2. -/
def initial (i : Bool) : ℝ := if i then 3 else 1

/-- Initial rates resulting from the heat balance. -/
def rate (i : Bool) : ℝ := if i then -2 else 2

/-- A trajectory realizing these derivatives at time zero. -/
def trajectory (t : ℝ) (i : Bool) : ℝ := initial i + rate i * t

/-- The affine trajectory realizes the two-body heat balance at time zero. -/
lemma heatBalance : coupled.IsHeatBalanceAt trajectory rate 0 := by
  constructor
  · intro i
    change HasDerivAt (fun s ↦ initial i + rate i * s) (rate i) 0
    simpa only [mul_one, id_eq] using
      ((hasDerivAt_id (0 : ℝ)).const_mul (rate i)).const_add (initial i)
  · intro i
    cases i <;> norm_num [coupled, inflow, trajectory, initial, rate, Fintype.sum_bool]

/-- The deviation derivative is exactly -4 at these initial temperatures. -/
lemma coupled_derivative :
    HasDerivAt (fun t ↦ coupled.deviation 2 (trajectory t)) (-4) 0 := by
  convert coupled.hasDerivAt_deviation 2 heatBalance using 1
  norm_num [coupled, dissipation, trajectory, initial, rate, Fintype.sum_bool]

/-- The same trajectory has zero total heat derivative. -/
lemma coupled_heat_derivative :
    HasDerivAt (fun t ↦ coupled.heat (trajectory t)) 0 0 :=
  coupled.hasDerivAt_heat heatBalance

/-! ## B. Two isolated bodies -/

/-- Two thermally isolated bodies. -/
def isolated : HeatNetwork Bool where
  capacity := fun _ ↦ 1
  conductance := fun _ _ ↦ 0
  capacity_pos := fun _ ↦ by norm_num
  conductance_nonneg := fun _ _ ↦ le_rfl
  conductance_symm := fun _ _ ↦ rfl

/-- The two different temperatures need not equilibrate without a conducting path. -/
lemma isolated_control : isolated.dissipation initial = 0 ∧ initial false ≠ initial true := by
  norm_num [isolated, dissipation, initial]

end

end Thermodynamics.HeatNetwork.Examples
