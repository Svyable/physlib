/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Linearized.TidalBlock

/-!
# Lowered linearized curvature

Lowering the first index with the flat metric makes the pair symmetries explicit.

## i. Overview

The four second derivatives in the linearized curvature formula give antisymmetry
in the first two indices and symmetry under pair exchange. The cyclic identity follows
from symmetry of the connection in its lower indices. No vacuum assumption is needed.

## ii. Key results

- `loweredCurvature_exchange` proves symmetry under exchange of index pairs.
- `loweredCurvature_cyclic` gives the algebraic Bianchi identity.

## iii. Table of contents

- A. Lowering the first index
- B. Curvature symmetries

## iv. References

* Component calculation from `linearizedRiemann_second`.
-/

@[expose] public section

namespace GeneralRelativity.Metrics.Linearized

open scoped SpaceTime

variable {d : ℕ} {P : MetricPerturbation d} {x : SpaceTime d}

/-!
## A. Lowering the first index
-/

/-- All four indices lowered, to first order about the flat metric. -/
noncomputable def loweredCurvature (P : MetricPerturbation d) (x : SpaceTime d)
    (a b c e : Fin 1 ⊕ Fin d) : ℝ :=
  minkowskiMatrix a a * linearizedRiemann P x a b c e

/-- Raising the first index recovers the original component. -/
lemma raise_loweredCurvature (P : MetricPerturbation d) (x : SpaceTime d)
    (a b c e : Fin 1 ⊕ Fin d) :
    linearizedRiemann P x a b c e = minkowskiMatrix a a * loweredCurvature P x a b c e := by
  cases a with
  | inl t =>
    rw [Subsingleton.elim t 0]
    simp [loweredCurvature]
  | inr i => simp [loweredCurvature]

/-- The second derivative of a metric component in two coordinate directions. -/
noncomputable def metricSecond (P : MetricPerturbation d) (x : SpaceTime d)
    (a b c e : Fin 1 ⊕ Fin d) : ℝ :=
  ∂_ a (∂_ b (fun y => P.hComp y c e)) x

/-- The sign from the inverse flat metric disappears after lowering. -/
lemma loweredCurvature_second (h : P.IsC2At x) (a b c e : Fin 1 ⊕ Fin d) :
    2 * loweredCurvature P x a b c e = metricSecond P x c b e a - metricSecond P x e b c a -
      metricSecond P x c a e b + metricSecond P x e a c b := by
  rw [loweredCurvature, mul_left_comm, linearizedRiemann_second h]
  cases a with
  | inl t =>
    rw [Subsingleton.elim t 0]
    simp [metricSecond]
  | inr i => simp [metricSecond]

/-!
## B. Curvature symmetries
-/

/-- Antisymmetry in the first pair of covariant indices. -/
lemma loweredCurvature_first (h : P.IsC2At x) (a b c e : Fin 1 ⊕ Fin d) :
    loweredCurvature P x a b c e = -loweredCurvature P x b a c e := by
  linarith only [loweredCurvature_second h a b c e, loweredCurvature_second h b a c e]

/-- Antisymmetry in the last pair of covariant indices. -/
lemma loweredCurvature_last (P : MetricPerturbation d) (x : SpaceTime d)
    (a b c e : Fin 1 ⊕ Fin d) :
    loweredCurvature P x a b c e = -loweredCurvature P x a b e c := by
  unfold loweredCurvature
  rw [linearizedRiemann_antisymm P x a b c e, mul_neg]

private lemma reverseSecond (h : P.IsC2At x) (a b c e : Fin 1 ⊕ Fin d) :
    metricSecond P x a b c e = metricSecond P x b a e c := by
  have hs : (fun y => P.hComp y c e) = fun y => P.hComp y e c :=
    funext fun y => P.hComp_symm y c e
  unfold metricSecond
  rw [SpaceTime.deriv_comm_at a b (h c e), hs]

/-- Exchange symmetry of the two antisymmetric pairs. -/
lemma loweredCurvature_exchange (h : P.IsC2At x) (a b c e : Fin 1 ⊕ Fin d) :
    loweredCurvature P x a b c e = loweredCurvature P x c e a b := by
  have hr := loweredCurvature_second h c e a b
  rw [reverseSecond h a e b c, reverseSecond h b e a c, reverseSecond h a c b e,
    reverseSecond h b c a e] at hr
  linarith only [hr, loweredCurvature_second h a b c e]

/-- The cyclic sum over the last three indices vanishes. -/
lemma loweredCurvature_cyclic (P : MetricPerturbation d) (x : SpaceTime d)
    (a b c e : Fin 1 ⊕ Fin d) :
    loweredCurvature P x a b c e + loweredCurvature P x a c e b +
      loweredCurvature P x a e b c = 0 := by
  have hs (i j : Fin 1 ⊕ Fin d) :
      (fun y => linearizedChristoffel P y a i j) = fun y => linearizedChristoffel P y a j i :=
    funext fun y => linearizedChristoffel_symm P y a i j
  unfold loweredCurvature linearizedRiemann
  rw [hs e b, hs c b, hs e c]
  ring

end GeneralRelativity.Metrics.Linearized
