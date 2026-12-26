/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Linearized.VacuumFrame

/-!
# Differential Bianchi identity and vacuum evolution

The electric and magnetic blocks obey coupled curl equations and two constraints.

## i. Overview

Partial derivatives are taken in a fixed inertial frame. The differential identity
is proved for linearized Riemann curvature by commuting derivatives of the connection.
The splitting argument also applies to any field satisfying the same flat equations.

## ii. Key results

- `linearized_bianchi` proves the cyclic differential identity.
- `vacuum_evolution` derives the two time derivatives.
- `vacuum_constraints` derives the two spatial divergence equations.

## iii. Table of contents

- A. Differential identity
- B. Evolution and constraints

## iv. References

* Direct derivation using the component conventions in the imported modules.
-/

@[expose] public section

namespace GeneralRelativity.Metrics.Linearized

open scoped SpaceTime

local notation "τ" => (Sum.inl 0 : FrameIndex)
local notation "sp" => (Sum.inr : Fin 3 → FrameIndex)

/-!
## A. Differential identity
-/

/-- A covariant curvature field in a fixed inertial frame. -/
abbrev CurvatureField := SpaceTime 3 → CurvatureArray

/-- The differential Bianchi identity with flat background derivative. -/
def FlatBianchi (R : CurvatureField) (x : SpaceTime 3) : Prop :=
  ∀ a b l m n : FrameIndex, ∂_ l (fun y => R y a b m n) x +
    ∂_ m (fun y => R y a b n l) x + ∂_ n (fun y => R y a b l m) x = 0

/-- Sufficient regularity for the cyclic cancellation. -/
def ConnectionC2 (P : MetricPerturbation 3) (x : SpaceTime 3) : Prop :=
  ∀ a b c, ContDiffAt ℝ 2 (fun y => linearizedChristoffel P y a b c) x

variable {P : MetricPerturbation 3} {x : SpaceTime 3} {R : CurvatureField}

private lemma deriv_lowered (h : ConnectionC2 P x) (l a b m n : FrameIndex) :
    ∂_ l (fun y => loweredCurvature P y a b m n) x = minkowskiMatrix a a *
      (∂_ l (∂_ m (fun y => linearizedChristoffel P y a n b)) x -
        ∂_ l (∂_ n (fun y => linearizedChristoffel P y a m b)) x) := by
  have hm := SpaceTime.deriv_differentiableAt m (h a n b)
  have hn := SpaceTime.deriv_differentiableAt n (h a m b)
  have hd : DifferentiableAt ℝ (fun y => ∂_ m (fun z => linearizedChristoffel P z a n b) y -
      ∂_ n (fun z => linearizedChristoffel P z a m b) y) x := hm.sub hn
  unfold loweredCurvature linearizedRiemann
  rw [SpaceTime.deriv_const_mul_at l _ hd, SpaceTime.deriv_sub_at l hm hn]

/-- The derivative of a curl has zero cyclic sum even without the vacuum equation. -/
lemma linearized_bianchi (h : ConnectionC2 P x) : FlatBianchi (loweredCurvature P) x := by
  intro a b l m n
  rw [deriv_lowered h, deriv_lowered h, deriv_lowered h,
    SpaceTime.deriv_comm_at l m (h a n b), SpaceTime.deriv_comm_at l n (h a m b),
    SpaceTime.deriv_comm_at m n (h a l b)]
  ring

/-!
## B. Evolution and constraints
-/

/-- Row-wise spatial curl with cyclic orientation. -/
noncomputable def rowCurl (F : SpaceTime 3 → SpatialBlock) (x : SpaceTime 3)
    (i j : Fin 3) : ℝ :=
  ∂_ (sp (j + 1)) (fun y => F y i (j + 2)) x -
    ∂_ (sp (j + 2)) (fun y => F y i (j + 1)) x

private lemma split_bianchi (h : FlatBianchi R x) (a b : FrameIndex)
    (U V : SpaceTime 3 → Fin 3 → ℝ)
    (hu : ∀ y j, R y a b τ (sp j) = U y j)
    (hv : ∀ y j, R y a b (sp (j + 1)) (sp (j + 2)) = V y j)
    (hs : ∀ y, VacuumFrame (R y)) (j : Fin 3) :
    ∂_ τ (fun y => V y j) x = ∂_ (sp (j + 1)) (fun y => U y (j + 2)) x -
      ∂_ (sp (j + 2)) (fun y => U y (j + 1)) x := by
  have he := h a b τ (sp (j + 1)) (sp (j + 2))
  have hr (y : SpaceTime 3) (k : Fin 3) : R y a b (sp k) τ = -U y k := by
    rw [(hs y).skew a b (sp k) τ, hu]
  simp only [hv, hr, hu, SpaceTime.deriv_neg_at] at he
  linarith only [he]

/-- The electric time derivative is curl B and the magnetic one is minus curl E. -/
lemma vacuum_evolution (hs : ∀ y, VacuumFrame (R y)) (h : FlatBianchi R x) (i j : Fin 3) :
    ∂_ τ (fun y => frameElectric (R y) i j) x =
      rowCurl (fun y => magneticBlock (R y)) x i j ∧
    ∂_ τ (fun y => magneticBlock (R y) i j) x =
      -rowCurl (fun y => frameElectric (R y)) x i j := by
  constructor
  · refine split_bianchi h (sp (i + 1)) (sp (i + 2))
      (fun y => magneticBlock (R y) i) (fun y => frameElectric (R y) i) ?_ ?_ hs j
    · intro y k
      rw [(hs y).swap, frameMagnetic_symm (hs y) i k]
      rfl
    · intro y k
      rw [← frameSpatial_eq (hs y)]
      rfl
  · have he := split_bianchi h τ (sp i) (fun y k => -frameElectric (R y) i k)
      (fun y => magneticBlock (R y) i) (fun y k => (neg_neg _).symm)
      (fun _ _ => rfl) hs j
    simp only [SpaceTime.deriv_neg_at] at he
    unfold rowCurl
    linarith only [he]

/-- Both divergence constraints follow from the all-spatial cyclic equations. -/
lemma vacuum_constraints (hs : ∀ y, VacuumFrame (R y)) (h : FlatBianchi R x) (i : Fin 3) :
    (∑ j, ∂_ (sp j) (fun y => frameElectric (R y) i j) x) = 0 ∧
    (∑ j, ∂_ (sp j) (fun y => magneticBlock (R y) i j) x) = 0 := by
  simp only [Fin.sum_univ_three]
  constructor
  · have he (y : SpaceTime 3) := (frameSpatial_eq (hs y)).symm
    simp only [he]
    exact h (sp (i + 1)) (sp (i + 2)) (sp 0) (sp 1) (sp 2)
  · exact h τ (sp i) (sp 0) (sp 1) (sp 2)

/-- Both curl equations for the curvature of a vacuum metric perturbation. -/
lemma linearized_vacuum_evolution (hs : ∀ y, P.IsC2At y) (hv : linearizedEinsteinVacuum P)
    (h : ConnectionC2 P x) (i j : Fin 3) :
    ∂_ τ (fun y => tidalBlock P y i j) x =
      rowCurl (fun y => magneticBlock (loweredCurvature P y)) x i j ∧
    ∂_ τ (fun y => magneticBlock (loweredCurvature P y) i j) x =
      -rowCurl (tidalBlock P) x i j := by
  have he (y : SpaceTime 3) : frameElectric (loweredCurvature P y) = tidalBlock P y := by
    funext k l
    simp only [frameElectric, loweredCurvature_electric (hs y), neg_neg]
  simpa only [he] using vacuum_evolution (fun y => vacuumFrame_linearized (hs y) hv)
    (linearized_bianchi h) i j

end GeneralRelativity.Metrics.Linearized
