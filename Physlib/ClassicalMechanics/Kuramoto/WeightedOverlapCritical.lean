/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.ClassicalMechanics.Kuramoto.WeightedOverlap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic.FinCases

/-!
# A physical critical signed-energy example

Three negatively stiff chords share three unit-resistance positive arms.

## i. Overview

The root has phase zero; one leaf also has phase zero and the other
two have phases plus and minus twice an angle of cosine one half.
The two longer arms are subdivided so every physical tree coupling
has positive stiffness. The three leaf chords have negative
stiffness of magnitude one third. Frequencies are tuned to cancel
the actual sine forces. The signed energy is a sum of three squares,
with a genuine nonconstant zero-energy perturbation.

## ii. Key results

- `criticalNetwork_locked`: actual finite sine-locked phases.
- `criticalNetwork_stiffness`: exact physical stiffnesses.
- `criticalTree_isTree` and `criticalNetwork_positive_support`: actual positive tree.
- `criticalNetwork_energy_squares`: exact nonnegative decomposition.
- `criticalNetwork_nonconstant_null`: attained critical linear energy.

## iii. Table of contents

- A. Physical network
- B. Critical linearized energy

## iv. References

The positive-tree linearized certificate is in
`Physlib.ClassicalMechanics.Kuramoto.WeightedOverlap`.
-/

@[expose] public section

namespace ClassicalMechanics.KuramotoNetwork

/-!
## A. Physical network
-/

/-- An angle with cosine one half. -/
noncomputable def criticalAngle : ℝ := Real.arccos (1/2)

private lemma criticalAngle_cos : Real.cos criticalAngle = 1/2 := by
  rw [criticalAngle,Real.cos_arccos] <;> norm_num

private lemma criticalAngle_cos_two : Real.cos (2*criticalAngle) = -(1/2) := by
  rw [Real.cos_two_mul,criticalAngle_cos]
  norm_num

private lemma criticalAngle_cos_four : Real.cos (4*criticalAngle) = -(1/2) := by
  rw [show 4*criticalAngle = 2*(2*criticalAngle) by ring,
    Real.cos_two_mul,criticalAngle_cos_two]
  norm_num

/-- Root zero, leaf one, long-arm intermediate and leaf pairs two-three and four-five. -/
def criticalPhaseIndex (i : Fin 6) : ℤ :=
  if i = 2 then 1 else if i = 3 then 2 else if i = 4 then -1 else if i = 5 then -2 else 0

/-- Actual real phase lifts. -/
noncomputable def criticalPhases (i : Fin 6) : ℝ :=
  (criticalPhaseIndex i : ℝ) * criticalAngle

private lemma critical_delta (i j : Fin 6) :
    criticalPhases j - criticalPhases i =
      ((criticalPhaseIndex j : ℝ) - (criticalPhaseIndex i : ℝ)) * criticalAngle := by
  unfold criticalPhases
  ring

/-- Four edges of the two long arms. -/
def criticalLongEdges : Finset (Fin 6 × Fin 6) := {(0,2),(2,3),(0,4),(4,5)}

/-- Three negatively stiff leaf chords. -/
def criticalChords : Finset (Fin 6 × Fin 6) := {(1,3),(1,5),(3,5)}

/-- All nonzero physical couplings are positive. -/
noncomputable def criticalCoupling (i j : Fin 6) : ℝ :=
  if edgeRep i j = (0,1) then 1
  else if edgeRep i j ∈ criticalLongEdges then 4
  else if edgeRep i j ∈ criticalChords then 2/3 else 0

/-- Frequencies cancel the native sine force at the specified phases. -/
noncomputable def criticalNetwork : KuramotoNetwork (Fin 6) where
  frequency := fun i ↦ -(∑ j, criticalCoupling i j *
    Real.sin (criticalPhases j - criticalPhases i))
  coupling := criticalCoupling
  coupling_nonneg := by intro i j; unfold criticalCoupling; split_ifs <;> norm_num
  coupling_symm := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [criticalCoupling,edgeRep,criticalLongEdges,criticalChords]

/-- The chosen native phase velocities vanish. -/
lemma criticalNetwork_locked (i : Fin 6) :
    criticalNetwork.phaseVelocity criticalPhases i = 0 := by
  simp [criticalNetwork,phaseVelocity]

/-- The short arm has stiffness one, each long arm edge two, and each chord minus one third. -/
lemma criticalNetwork_stiffness (i j : Fin 6) (h : i < j) :
    criticalNetwork.stiffness criticalPhases i j =
      if (i,j) = (0,1) then 1 else if (i,j) ∈ criticalLongEdges then 2
      else if (i,j) ∈ criticalChords then -(1/3) else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [stiffness,criticalNetwork,criticalCoupling,edgeRep,criticalLongEdges,
      criticalChords,critical_delta,criticalPhaseIndex,Real.cos_neg,
      criticalAngle_cos,criticalAngle_cos_two,criticalAngle_cos_four] at *

/-- The actual positive-backbone graph. -/
def criticalTree : SimpleGraph (Fin 6) where
  Adj i j := edgeRep i j ∈ insert (0,1) criticalLongEdges
  symm := ⟨by intro i j; fin_cases i <;> fin_cases j <;>
    norm_num [edgeRep,criticalLongEdges]⟩
  loopless := ⟨by intro i; fin_cases i <;> norm_num [edgeRep,criticalLongEdges]⟩

private instance : DecidableRel criticalTree.Adj := fun i j ↦
  inferInstanceAs (Decidable (edgeRep i j ∈ insert (0,1) criticalLongEdges))

/-- The five positive connections really form a tree. -/
lemma criticalTree_isTree : criticalTree.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  constructor
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨0,fun i ↦ ?_⟩
    fin_cases i
    · exact ⟨.nil⟩
    · exact ⟨.cons (by decide) .nil⟩
    · exact ⟨.cons (by decide) .nil⟩
    · exact ⟨.cons (v := 2) (by decide) (.cons (by decide) .nil)⟩
    · exact ⟨.cons (by decide) .nil⟩
    · exact ⟨.cons (v := 4) (by decide) (.cons (by decide) .nil)⟩
  · rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
    decide

/-- The actual positive-stiffness support agrees exactly with the finite tree. -/
lemma criticalNetwork_positive_support (i j : Fin 6) :
    criticalTree.Adj i j ↔ edgeRep i j ∈ criticalNetwork.positivePairs criticalPhases := by
  fin_cases i <;> fin_cases j <;>
    norm_num [criticalTree,positivePairs,orientedPairs,edgeRep,criticalLongEdges,
      criticalChords,criticalNetwork_stiffness]

/-!
## B. Critical linearized energy
-/

/-- The signed energy is exactly the square of the summed leaf displacement, plus the
two deviations from linear interpolation along the long arms. -/
lemma criticalNetwork_energy_squares (x : Fin 6 → ℝ) :
    criticalNetwork.signedEnergy criticalPhases x =
      (x 1 + x 3 + x 5 - 3*x 0)^2 / 3 +
        (x 0 - 2*x 2 + x 3)^2 + (x 0 - 2*x 4 + x 5)^2 := by
  have hpairs : orientedPairs (Fin 6) =
      {(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),
        (2,3),(2,4),(2,5),(3,4),(3,5),(4,5)} := by decide
  rw [signedEnergy,hpairs]
  norm_num [Finset.sum_insert,criticalNetwork_stiffness,criticalLongEdges,criticalChords]
  ring

/-- All perturbations have nonnegative signed linearized energy. -/
lemma criticalNetwork_energy_nonneg (x : Fin 6 → ℝ) :
    0 ≤ criticalNetwork.signedEnergy criticalPhases x := by
  rw [criticalNetwork_energy_squares]
  positivity

/-- Equality is attained by a nonconstant perturbation; no nonlinear conclusion is imposed. -/
lemma criticalNetwork_nonconstant_null :
    ∃ x : Fin 6 → ℝ, x 1 ≠ x 3 ∧ criticalNetwork.signedEnergy criticalPhases x = 0 := by
  let x : Fin 6 → ℝ := fun i ↦ if i = 1 then 1 else if i = 2 then -(1/2)
    else if i = 3 then -1 else 0
  refine ⟨x,?_,?_⟩
  · norm_num [x]
  · rw [criticalNetwork_energy_squares]
    norm_num [x]

end ClassicalMechanics.KuramotoNetwork
