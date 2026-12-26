/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.ClassicalMechanics.Kuramoto.SignedOverlap
public import Mathlib.Tactic.FinCases

/-!
# Cancellation controls for signed path overlap

Raw edge overlap need not be effective signed overlap.

## i. Overview

A backtracking walk on a tree crosses another path's edge twice
with opposite signs. A separate off-tree example uses two simple
paths whose shared edges carry opposite orientations. The latter is
only an algebraic incidence example and does not assert a spectral
criterion for a cyclic positive backbone.

## ii. Key results

- `backtrack_signed_cancellation`: a raw common edge cancels.
- `offTree_signed_cancellation`: a simple-path signed overlap cancels off-tree.

## iii. Table of contents

- A. Backtracking path
- B. Off-tree simple-path control

## iv. References

The signed intersection formula is in
`Physlib.ClassicalMechanics.Kuramoto.SignedOverlap`.
-/

@[expose] public section

namespace ClassicalMechanics.KuramotoNetwork

/-!
## A. Backtracking path
-/

/-- The walk travels along the path to vertex two, then traverses and returns on edge two-three. -/
def backtrackWalk : (⊤ : SimpleGraph (Fin 5)).Walk 0 2 :=
  .cons (v := 1) (by decide) (.cons (v := 2) (by decide)
    (.cons (v := 3) (by decide) (.cons (v := 2) (by decide) .nil)))

/-- The second walk traverses the other two edges of the underlying four-edge path. -/
def forwardWalk : (⊤ : SimpleGraph (Fin 5)).Walk 2 4 :=
  .cons (v := 3) (by decide) (.cons (v := 4) (by decide) .nil)

/-- The two raw edge lists share the middle edge, but its signed weight in the first is zero. -/
lemma backtrack_signed_cancellation :
    (2,3) ∈ (backtrackWalk.darts.map fun d ↦ edgeRep d.fst d.snd) ∧
    (2,3) ∈ (forwardWalk.darts.map fun d ↦ edgeRep d.fst d.snd) ∧
    walkIncidence backtrackWalk (2,3) = 0 ∧
    walkIncidence forwardWalk (2,3) = 1 ∧
    (∑ e ∈ ({(0,1),(1,2),(2,3),(3,4)} : Finset (Fin 5 × Fin 5)),
      walkIncidence backtrackWalk e * walkIncidence forwardWalk e) = 0 := by
  norm_num [backtrackWalk,forwardWalk,walkIncidence,dartSign,edgeRep,
    SimpleGraph.Walk.darts_cons,Finset.sum_insert]

/-!
## B. Off-tree simple-path control
-/

/-- First simple path of the off-tree intersection control. -/
def cancelWalkA : (⊤ : SimpleGraph (Fin 5)).Walk 0 3 :=
  .cons (v := 1) (by decide) (.cons (v := 2) (by decide)
    (.cons (v := 3) (by decide) .nil))

/-- Second simple path shares one edge forward and another in reverse. -/
def cancelWalkB : (⊤ : SimpleGraph (Fin 5)).Walk 0 4 :=
  .cons (v := 1) (by decide) (.cons (v := 3) (by decide)
    (.cons (v := 2) (by decide) (.cons (v := 4) (by decide) .nil)))

/-- On a cyclic backbone, the two shared edges have opposite signs and their
unit-weight cross entry cancels. This is not a tree energy test. -/
lemma offTree_signed_cancellation :
    (cancelWalkA.darts.map (fun d ↦ edgeRep d.fst d.snd)).Nodup ∧
    (cancelWalkB.darts.map (fun d ↦ edgeRep d.fst d.snd)).Nodup ∧
    walkIncidence cancelWalkA (0,1) * walkIncidence cancelWalkB (0,1) = 1 ∧
    walkIncidence cancelWalkA (2,3) * walkIncidence cancelWalkB (2,3) = -1 ∧
    (∑ e ∈ ({(0,1),(1,2),(2,3),(1,3),(2,4)} : Finset (Fin 5 × Fin 5)),
      walkIncidence cancelWalkA e * walkIncidence cancelWalkB e) = 0 := by
  norm_num [cancelWalkA,cancelWalkB,walkIncidence,dartSign,edgeRep,
    SimpleGraph.Walk.darts_cons,Finset.sum_insert]

end ClassicalMechanics.KuramotoNetwork
