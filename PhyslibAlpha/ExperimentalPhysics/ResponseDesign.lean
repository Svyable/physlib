/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Logic.Relation

/-!
# Identifying response differences under a shared background

A chain of shared measurement conditions determines exactly which response
differences can be recovered from additive readings.

## i. Overview

Suppose the reading for stimulus `x` under condition `t` is `f x + b t`.
The unknown background may vary freely between conditions. It is the same for
all stimuli measured in the same condition. For instance, a condition could
specify the timing of a trigger and the signal could be an entire voltage trace.

The design records which pairs were measured. Two stimuli can be compared
directly if they share a condition. Comparisons can also be chained. If there
is no such chain, a shift of one component can be absorbed in the background.
This concerns noiseless readings or exact means under the additive model.

## ii. Key results

* `ResponseDesign.contrast_of_chain` identifies a difference by chained comparisons.
* `ResponseDesign.identifiable_iff` proves the converse for every nontrivial signal group.

## iii. Table of contents

- A. Shared measurement conditions
- B. Exact criterion for identification

## iv. References

The proof uses the equivalence closure `Relation.EqvGen` in Mathlib.
-/

@[expose] public section

namespace ResponseDesign

variable {X T G : Type*} [AddCommGroup G]

/-! ## A. Shared measurement conditions -/

/-- Two stimuli share at least one observed condition. -/
def share (obs : X → T → Prop) (x y : X) : Prop :=
  ∃ t, obs x t ∧ obs y t

/-- Every pair of additive models agreeing on the observed entries gives the
same response difference between `x` and `y`. -/
def Identifiable (G : Type*) [AddCommGroup G] (obs : X → T → Prop) (x y : X) : Prop :=
  ∀ (f g : X → G) (b c : T → G), (∀ u t, obs u t → f u + b t = g u + c t) →
    f x - f y = g x - g y

/-! ## B. Exact criterion for identification -/

/-- Background terms cancel along any chain of shared measurement conditions. -/
lemma contrast_of_chain {obs : X → T → Prop} {x y : X}
    (h : Relation.EqvGen (share obs) x y) : Identifiable G obs x y := by
  intro f g b c agree
  rw [sub_eq_sub_iff_sub_eq_sub]
  induction h with
  | rel u v huv =>
    obtain ⟨t, hu, hv⟩ := huv
    rw [← sub_eq_sub_iff_sub_eq_sub, ← add_sub_add_right_eq_sub (f u) (f v) (b t),
      agree u t hu, agree v t hv, add_sub_add_right_eq_sub]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A stimulus contrast is identifiable exactly within a connected component.
For necessity, a shift on the component of `x` can be assigned either to its
stimuli or to all the conditions under which they were measured. -/
lemma identifiable_iff (G : Type*) [AddCommGroup G] [Nontrivial G]
    (obs : X → T → Prop) (x y : X) :
    Identifiable G obs x y ↔ Relation.EqvGen (share obs) x y := by
  classical
  refine ⟨fun h ↦ ?_, contrast_of_chain⟩
  by_contra hxy
  obtain ⟨δ, hδ⟩ := exists_ne (0 : G)
  let f : X → G := fun u ↦ if Relation.EqvGen (share obs) x u then δ else 0
  let c : T → G := fun t ↦
    if ∃ v, Relation.EqvGen (share obs) x v ∧ obs v t then δ else 0
  have agree : ∀ u t, obs u t → f u + 0 = 0 + c t := by
    intro u t hu
    have iff' : Relation.EqvGen (share obs) x u ↔
        ∃ v, Relation.EqvGen (share obs) x v ∧ obs v t := by
      refine ⟨fun hx ↦ ⟨u, hx, hu⟩, ?_⟩
      rintro ⟨v, hv, ht⟩
      exact .trans x v u hv (.rel v u ⟨t, ht, hu⟩)
    simp only [f, c, add_zero, zero_add, iff']
  have bad := h f (fun _ ↦ 0) (fun _ ↦ 0) c agree
  apply hδ
  simpa [f, Relation.EqvGen.refl, hxy] using bad

end ResponseDesign
