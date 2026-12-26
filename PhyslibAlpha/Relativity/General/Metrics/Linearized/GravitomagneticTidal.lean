/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Linearized.RiemannCurv

/-!
# Gravitomagnetic tidal curvature

Mixed linearized curvature measures the spatial variation of the curl of the time-space
components together with a correction from the changing spatial metric.

## i. Overview

Write `C(a,j,k) = ∂ⱼ hₖₐ - ∂ₖ hⱼₐ` for a spatial curl component of column `a`.
For the time column this is the curl of the time-space perturbation, with no normalization
factor. The background has positive time signature. In these conventions the component
`2 R⁰ᵢⱼₖ` equals `∂ᵢ C(0,j,k) - ∂₀ C(i,j,k)`. The second term vanishes for stationary
spatial components. The time-space components themselves may still depend on time.

## ii. Key results

- `linearizedRiemann_mixed_curl` computes the mixed curvature for a general perturbation.
- `linearizedRiemann_mixed_eq_gradient_iff` characterizes when the gradient alone suffices.
- `linearizedRiemann_mixed_stationary` gives the stationary spatial metric case.

## iii. Table of contents

- A. Spatial curl of a metric column
- B. Mixed curvature and the stationary limit

## iv. References

* Direct calculation using the conventions of `linearizedChristoffel` and `linearizedRiemann`.
-/

@[expose] public section

namespace GeneralRelativity.Metrics.Linearized

open scoped SpaceTime

variable {d : ℕ} {P : MetricPerturbation d} {x : SpaceTime d}

/-!
## A. Spatial curl of a metric column
-/

/-- Spatial exterior derivative of the spatial part of column `a` of the perturbation. -/
noncomputable def MetricPerturbation.columnCurl (P : MetricPerturbation d)
    (a : Fin 1 ⊕ Fin d) (j k : Fin d) (x : SpaceTime d) : ℝ :=
  ∂_ (.inr j) (fun z => P.hComp z (.inr k) a) x -
    ∂_ (.inr k) (fun z => P.hComp z (.inr j) a) x

/-- Differentiate the two entries of a spatial curl. -/
lemma MetricPerturbation.deriv_columnCurl (h : P.IsC2At x)
    (μ a : Fin 1 ⊕ Fin d) (j k : Fin d) :
    ∂_ μ (P.columnCurl a j k) x =
      ∂_ μ (∂_ (.inr j) (fun z => P.hComp z (.inr k) a)) x -
      ∂_ μ (∂_ (.inr k) (fun z => P.hComp z (.inr j) a)) x :=
  SpaceTime.deriv_sub_at μ (SpaceTime.deriv_differentiableAt (.inr j) (h (.inr k) a))
    (SpaceTime.deriv_differentiableAt (.inr k) (h (.inr j) a))

private lemma timeRow (x : SpaceTime d) (l : Fin 1 ⊕ Fin d) :
    (CoordinateMetric.minkowski d).ginvComp x (.inl 0) l =
      minkowskiMatrix (.inl 0) l := by
  exact realLorentzTensor.contrMetric_repr_apply_eq_minkowskiMatrix (d := d) ![Sum.inl 0, l]

private lemma timeConnection (P : MetricPerturbation d) (x : SpaceTime d)
    (a b : Fin 1 ⊕ Fin d) :
    linearizedChristoffel P x (.inl 0) a b = (1 / 2) *
      (∂_ a (fun z => P.hComp z b (.inl 0)) x +
       ∂_ b (fun z => P.hComp z a (.inl 0)) x -
       ∂_ (.inl 0) (fun z => P.hComp z a b) x) := by
  simp only [linearizedChristoffel, timeRow]
  rw [Finset.sum_eq_single (Sum.inl 0)]
  · rw [minkowskiMatrix.inl_0_inl_0, one_mul]
  · intro l _ hl
    rw [minkowskiMatrix.off_diag_zero (Ne.symm hl), zero_mul]
  · simp

private lemma deriv_timeConnection (h : P.IsC2At x) (μ a b : Fin 1 ⊕ Fin d) :
    ∂_ μ (fun y => linearizedChristoffel P y (.inl 0) a b) x = (1 / 2) *
      (∂_ μ (∂_ a (fun z => P.hComp z b (.inl 0))) x +
       ∂_ μ (∂_ b (fun z => P.hComp z a (.inl 0))) x -
       ∂_ μ (∂_ (.inl 0) (fun z => P.hComp z a b)) x) := by
  have ha := SpaceTime.deriv_differentiableAt a (h b (.inl 0))
  have hb := SpaceTime.deriv_differentiableAt b (h a (.inl 0))
  have ht := SpaceTime.deriv_differentiableAt (.inl 0) (h a b)
  have hs : DifferentiableAt ℝ (fun y =>
      ∂_ a (fun z => P.hComp z b (.inl 0)) y + ∂_ b (fun z => P.hComp z a (.inl 0)) y) x :=
    ha.add hb
  have hd : DifferentiableAt ℝ (fun y =>
      ∂_ a (fun z => P.hComp z b (.inl 0)) y + ∂_ b (fun z => P.hComp z a (.inl 0)) y -
      ∂_ (.inl 0) (fun z => P.hComp z a b) y) x := hs.sub ht
  simp only [timeConnection]
  rw [SpaceTime.deriv_const_mul_at μ _ hd, SpaceTime.deriv_sub_at μ hs ht,
    SpaceTime.deriv_add_at μ ha hb]

/-!
## B. Mixed curvature and the stationary limit
-/

/-- Twice the mixed curvature is the spatial gradient of the time-column curl minus
the time derivative of the corresponding spatial-column curl. -/
lemma linearizedRiemann_mixed_curl (h : P.IsC2At x) (i j k : Fin d) :
    2 * linearizedRiemann P x (.inl 0) (.inr i) (.inr j) (.inr k) =
      ∂_ (.inr i) (P.columnCurl (.inl 0) j k) x -
      ∂_ (.inl 0) (P.columnCurl (.inr i) j k) x := by
  simp only [linearizedRiemann, deriv_timeConnection h, MetricPerturbation.deriv_columnCurl h]
  rw [SpaceTime.deriv_comm_at (.inr j) (.inr k) (h (.inr i) (.inl 0)),
    SpaceTime.deriv_comm_at (.inr j) (.inr i) (h (.inr k) (.inl 0)),
    SpaceTime.deriv_comm_at (.inr k) (.inr i) (h (.inr j) (.inl 0)),
    SpaceTime.deriv_comm_at (.inr j) (.inl 0) (h (.inr k) (.inr i)),
    SpaceTime.deriv_comm_at (.inr k) (.inl 0) (h (.inr j) (.inr i))]
  ring

/-- The gradient formula holds precisely when the corresponding spatial curl is
instantaneously constant in time. -/
lemma linearizedRiemann_mixed_eq_gradient_iff (h : P.IsC2At x) (i j k : Fin d) :
    2 * linearizedRiemann P x (.inl 0) (.inr i) (.inr j) (.inr k) =
      ∂_ (.inr i) (P.columnCurl (.inl 0) j k) x ↔
      ∂_ (.inl 0) (P.columnCurl (.inr i) j k) x = 0 := by
  rw [linearizedRiemann_mixed_curl h]
  exact sub_eq_self

/-- Stationarity of the spatial block near the observation point suffices. -/
lemma linearizedRiemann_mixed_stationary (h : P.IsC2At x)
    (hs : ∀ a b : Fin d, ∀ᶠ y in nhds x,
      ∂_ (.inl 0) (fun z => P.hComp z (.inr a) (.inr b)) y = 0) (i j k : Fin d) :
    2 * linearizedRiemann P x (.inl 0) (.inr i) (.inr j) (.inr k) =
      ∂_ (.inr i) (P.columnCurl (.inl 0) j k) x := by
  apply (linearizedRiemann_mixed_eq_gradient_iff h i j k).2
  have hz (a b : Fin d) :
      ∂_ (.inr a) (∂_ (.inl 0) (fun z => P.hComp z (.inr b) (.inr i))) x = 0 := by
    have he : ∂_ (.inl 0) (fun z => P.hComp z (.inr b) (.inr i)) =ᶠ[nhds x]
        fun _ => (0 : ℝ) := hs b i
    rw [SpaceTime.deriv_congr_nhds _ he, SpaceTime.deriv_const_at]
  rw [MetricPerturbation.deriv_columnCurl h,
    SpaceTime.deriv_comm_at (.inl 0) (.inr j) (h (.inr k) (.inr i)),
    SpaceTime.deriv_comm_at (.inl 0) (.inr k) (h (.inr j) (.inr i)),
    hz, hz, sub_self]

end GeneralRelativity.Metrics.Linearized
