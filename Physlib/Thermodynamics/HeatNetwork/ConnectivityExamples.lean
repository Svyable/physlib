/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.Thermodynamics.HeatNetwork.Connectivity
public import Physlib.Thermodynamics.HeatNetwork.ConvergenceExamples

/-!
# Connectivity controls for positive thermal gaps

## i. Overview

The earlier exact two-body gap and disconnected falsifier are consumed by the connectivity
equivalence. A one-body network illustrates that its mean-zero space is trivial.

## ii. Key results

- `coupled_connected`: the positive gap of the coupled pair certifies connectivity.
- `isolated_not_connected`: the isolated pair cannot be connected.
- `single_hasGap`: any gap holds for a single body.

## iii. Table of contents

- A. Two-body controls
- B. One body

## iv. References

The concrete heat networks from `Physlib.Thermodynamics.HeatNetwork.ConvergenceExamples`.
-/

@[expose] public section

namespace Thermodynamics.HeatNetwork.Examples

noncomputable section

/-! ## A. Two-body controls -/

/-- The gap-two certificate implies connectivity of the coupled pair. -/
lemma coupled_connected : coupled.Connected :=
  coupled.connected_of_pos_hasGap (by norm_num) coupled_hasGap

/-- The disconnected pair cannot have a positive gap. -/
lemma isolated_not_connected : ¬ isolated.Connected := by
  intro h
  obtain ⟨g, hg, hgap⟩ := isolated.exists_pos_hasGap h
  exact isolated_not_hasGap hg hgap

/-! ## B. One body -/

/-- A single isolated body of unit capacity. -/
def single : HeatNetwork Unit where
  capacity := fun _ ↦ 1
  conductance := fun _ _ ↦ 0
  capacity_pos := fun _ ↦ by norm_num
  conductance_nonneg := fun _ _ ↦ le_rfl
  conductance_symm := fun _ _ ↦ rfl

/-- The one-body Rayleigh certificate is vacuous, even for a large gap. -/
lemma single_hasGap (g : ℝ) : single.HasGap g :=
  single.hasGap_of_subsingleton g

end

end Thermodynamics.HeatNetwork.Examples
