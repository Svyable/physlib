/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Linearized.EinsteinVacuum

/-!
# The electric tidal block of linearized curvature

The spatial block `Rⁱ₀ⱼ₀` is symmetric, and its trace vanishes in a four-dimensional vacuum.

## i. Overview

For a twice continuously differentiable perturbation, commuting mixed partial derivatives
reduces the curvature to four second derivatives of the metric. Symmetry of the tidal block
follows for arbitrary perturbations, including time-dependent ones. Its trace is the time
component of the Ricci tensor. The contraction of the Einstein tensor then gives a zero
trace in vacuum in three spatial dimensions.

## ii. Key results

- `linearizedRiemann_second` expresses curvature directly in metric derivatives.
- `tidalBlock_symm` gives symmetry in any spatial dimension.
- `linearizedEinsteinVacuum.tidal_trace` derives the trace constraint from the field equations.

## iii. Table of contents

- A. Curvature from second derivatives
- B. Tidal symmetry and trace

## iv. References

* Direct calculation from `linearizedRiemann` and `linearizedEinstein`.
-/

@[expose] public section

namespace GeneralRelativity.Metrics.Linearized

open scoped SpaceTime

variable {d : ℕ} {P : MetricPerturbation d} {x : SpaceTime d}

/-!
## A. Curvature from second derivatives
-/

private lemma flatEntry (x : SpaceTime d) (r l : Fin 1 ⊕ Fin d) :
    (CoordinateMetric.minkowski d).ginvComp x r l = minkowskiMatrix r l :=
  realLorentzTensor.contrMetric_repr_apply_eq_minkowskiMatrix (d := d) ![r, l]

private lemma connection (P : MetricPerturbation d) (x : SpaceTime d)
    (r a b : Fin 1 ⊕ Fin d) :
    linearizedChristoffel P x r a b = ((1 / 2) * minkowskiMatrix r r) *
      (∂_ a (fun z => P.hComp z b r) x + ∂_ b (fun z => P.hComp z a r) x -
        ∂_ r (fun z => P.hComp z a b) x) := by
  simp only [linearizedChristoffel, flatEntry]
  rw [Finset.sum_eq_single r]
  · rw [mul_assoc]
  · intro l _ hl
    rw [minkowskiMatrix.off_diag_zero (Ne.symm hl), zero_mul]
  · simp

private lemma connection_deriv (h : P.IsC2At x) (m r a b : Fin 1 ⊕ Fin d) :
    ∂_ m (fun y => linearizedChristoffel P y r a b) x =
      ((1 / 2) * minkowskiMatrix r r) *
      (∂_ m (∂_ a (fun z => P.hComp z b r)) x + ∂_ m (∂_ b (fun z => P.hComp z a r)) x -
        ∂_ m (∂_ r (fun z => P.hComp z a b)) x) := by
  have ha := SpaceTime.deriv_differentiableAt a (h b r)
  have hb := SpaceTime.deriv_differentiableAt b (h a r)
  have hr := SpaceTime.deriv_differentiableAt r (h a b)
  have hs : DifferentiableAt ℝ (fun y =>
      ∂_ a (fun z => P.hComp z b r) y + ∂_ b (fun z => P.hComp z a r) y) x := ha.add hb
  have hd : DifferentiableAt ℝ (fun y =>
      ∂_ a (fun z => P.hComp z b r) y + ∂_ b (fun z => P.hComp z a r) y -
      ∂_ r (fun z => P.hComp z a b) y) x := hs.sub hr
  simp only [connection]
  rw [SpaceTime.deriv_const_mul_at m _ hd, SpaceTime.deriv_sub_at m hs hr,
    SpaceTime.deriv_add_at m ha hb]

/-- The four surviving terms after commuting the mixed partials in the connection. -/
lemma linearizedRiemann_second (h : P.IsC2At x) (r s m n : Fin 1 ⊕ Fin d) :
    2 * linearizedRiemann P x r s m n = minkowskiMatrix r r *
      (∂_ m (∂_ s (fun z => P.hComp z n r)) x - ∂_ n (∂_ s (fun z => P.hComp z m r)) x -
       ∂_ m (∂_ r (fun z => P.hComp z n s)) x + ∂_ n (∂_ r (fun z => P.hComp z m s)) x) := by
  simp only [linearizedRiemann, connection_deriv h]
  rw [SpaceTime.deriv_comm_at m n (h s r)]
  ring

/-!
## B. Tidal symmetry and trace
-/

/-- Electric tidal block in the background time frame, with the first index raised. -/
noncomputable def tidalBlock (P : MetricPerturbation d) (x : SpaceTime d) (i j : Fin d) : ℝ :=
  linearizedRiemann P x (.inr i) (.inl 0) (.inr j) (.inl 0)

/-- Symmetry of the electric tidal block, without a stationarity hypothesis. -/
lemma tidalBlock_symm (h : P.IsC2At x) (i j : Fin d) :
    tidalBlock P x i j = tidalBlock P x j i := by
  have hs (a b : Fin 1 ⊕ Fin d) :
      (fun z => P.hComp z a b) = fun z => P.hComp z b a :=
    funext fun z => P.hComp_symm z a b
  have hij := linearizedRiemann_second h (.inr i) (.inl 0) (.inr j) (.inl 0)
  have hji := linearizedRiemann_second h (.inr j) (.inl 0) (.inr i) (.inl 0)
  rw [minkowskiMatrix.inr_i_inr_i, hs (.inr j) (.inr i), hs (.inr j) (.inl 0),
    SpaceTime.deriv_comm_at (.inr j) (.inr i) (h (.inl 0) (.inl 0)),
    SpaceTime.deriv_comm_at (.inr j) (.inl 0) (h (.inl 0) (.inr i))] at hij
  rw [minkowskiMatrix.inr_i_inr_i, hs (.inr i) (.inl 0),
    SpaceTime.deriv_comm_at (.inr i) (.inl 0) (h (.inl 0) (.inr j))] at hji
  unfold tidalBlock
  linarith only [hij, hji]

/-- The time component of the Ricci tensor contracts exactly the spatial tidal diagonal. -/
lemma tidalBlock_trace (P : MetricPerturbation d) (x : SpaceTime d) :
    ∑ i, tidalBlock P x i i = linearizedRicci P x (.inl 0) (.inl 0) := by
  rw [linearizedRicci, Fintype.sum_sum_type, Fin.sum_univ_one]
  have hz : linearizedRiemann P x (.inl 0) (.inl 0) (.inl 0) (.inl 0) = 0 := sub_self _
  simp only [hz, zero_add, tidalBlock]

/-- In four spacetime dimensions the vacuum Einstein equations imply zero Ricci curvature. -/
lemma linearizedEinsteinVacuum.ricci_eq_zero {P : MetricPerturbation 3}
    (hv : linearizedEinsteinVacuum P) (x : SpaceTime 3) (a b : Fin 1 ⊕ Fin 3) :
    linearizedRicci P x a b = 0 := by
  have hc := sum_ginvComp_mul_linearizedEinstein P x
  simp only [hv x, mul_zero, Finset.sum_const_zero] at hc
  have hs : linearizedRicciScalar P x = 0 := by
    norm_num at hc
    linarith only [hc]
  simpa only [linearizedEinstein, hs, mul_zero, sub_zero] using hv x a b

/-- A vacuum perturbation has trace-free tidal curvature. -/
lemma linearizedEinsteinVacuum.tidal_trace {P : MetricPerturbation 3}
    (hv : linearizedEinsteinVacuum P) (x : SpaceTime 3) :
    ∑ i, tidalBlock P x i i = 0 := by
  rw [tidalBlock_trace, hv.ricci_eq_zero]

end GeneralRelativity.Metrics.Linearized
