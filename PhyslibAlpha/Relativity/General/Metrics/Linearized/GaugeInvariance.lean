/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Linearized.GaugeTransform
public import PhyslibAlpha.Relativity.General.Metrics.Linearized.Linearity

/-!
# Gauge invariance of linearized curvature

Adding the symmetric gradient of a smooth displacement leaves the linearized Riemann tensor
unchanged.

## i. Overview

A pure gauge can have nonzero connection coefficients. The connection is a second derivative
of the displacement with one index raised by the flat background. Its alternating derivative
vanishes by commutation of the two outer partial derivatives. This separates changes in the
coordinate connection from genuine tidal curvature.

## ii. Key results

- `linearizedChristoffel_pureGauge` computes the connection of a pure gauge.
- `linearizedRiemann_pureGauge` gives zero curvature for a pure gauge.
- `linearizedRiemann_gaugeTransform` proves invariance for every component.

## iii. Table of contents

- A. The pure gauge connection
- B. Curvature invariance

## iv. References

* Direct calculation from the definitions in `GaugeTransform` and `RiemannCurv`.
-/

@[expose] public section

namespace GeneralRelativity.Metrics.Linearized

open TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

variable {d : ℕ} {ξ : SpaceTime d → SpaceTime d}

/-!
## A. The pure gauge connection
-/

private lemma gaugePartial {x : SpaceTime d} {f : SpaceTime d → ℝ}
    (h : ContDiffAt ℝ 3 f x) (μ : Fin 1 ⊕ Fin d) :
    ContDiffAt ℝ 2 (∂_ μ f) x := by
  change ContDiffAt ℝ 2 (fun y => fderiv ℝ f y (Lorentz.Vector.basis μ)) x
  exact (h.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const

/-- A displacement with three continuous derivatives produces a twice differentiable
metric perturbation. -/
lemma MetricPerturbation.pureGauge_isC2At
    (hξ : ∀ i : Fin 1 ⊕ Fin d, ContDiff ℝ 3 (fun z => ξ z i)) (x : SpaceTime d) :
    (MetricPerturbation.pureGauge ξ).IsC2At x := by
  intro μ ν
  simp only [MetricPerturbation.pureGauge_hComp]
  exact (gaugePartial (hξ ν).contDiffAt μ).add (gaugePartial (hξ μ).contDiffAt ν)

private lemma flatInverseEntry (x : SpaceTime d) (ρ l : Fin 1 ⊕ Fin d) :
    (CoordinateMetric.minkowski d).ginvComp x ρ l = minkowskiMatrix ρ l := by
  exact realLorentzTensor.contrMetric_repr_apply_eq_minkowskiMatrix (d := d) ![ρ, l]

/-- A pure gauge contributes the Hessian of the displacement with the first index raised. -/
lemma linearizedChristoffel_pureGauge
    (hξ : ∀ i : Fin 1 ⊕ Fin d, ContDiff ℝ 3 (fun z => ξ z i))
    (x : SpaceTime d) (ρ μ ν : Fin 1 ⊕ Fin d) :
    linearizedChristoffel (MetricPerturbation.pureGauge ξ) x ρ μ ν =
      minkowskiMatrix ρ ρ * ∂_ μ (∂_ ν (fun z => ξ z ρ)) x := by
  have h : ∀ i : Fin 1 ⊕ Fin d, ContDiffAt ℝ 2 (fun z => ξ z i) x :=
    fun i => (hξ i).contDiffAt.of_le (by norm_num)
  have hd := fun i j => SpaceTime.deriv_differentiableAt i (h j)
  simp only [linearizedChristoffel, flatInverseEntry, MetricPerturbation.pureGauge_hComp]
  rw [Finset.sum_eq_single ρ]
  · rw [SpaceTime.deriv_add_at μ (hd ν ρ) (hd ρ ν),
      SpaceTime.deriv_add_at ν (hd μ ρ) (hd ρ μ),
      SpaceTime.deriv_add_at ρ (hd μ ν) (hd ν μ),
      SpaceTime.deriv_comm_at ν μ (h ρ), SpaceTime.deriv_comm_at ρ μ (h ν),
      SpaceTime.deriv_comm_at ρ ν (h μ)]
    ring
  · intro l _ hl
    rw [minkowskiMatrix.off_diag_zero (Ne.symm hl), zero_mul]
  · simp

/-!
## B. Curvature invariance
-/

/-- The alternating derivative of a pure gauge connection is zero in every dimension. -/
lemma linearizedRiemann_pureGauge
    (hξ : ∀ i : Fin 1 ⊕ Fin d, ContDiff ℝ 3 (fun z => ξ z i)) (x : SpaceTime d)
    (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    linearizedRiemann (MetricPerturbation.pureGauge ξ) x ρ σ μ ν = 0 := by
  have h := gaugePartial (x := x) (hξ ρ).contDiffAt σ
  simp only [linearizedRiemann, linearizedChristoffel_pureGauge hξ]
  rw [SpaceTime.deriv_const_mul_at μ _ (SpaceTime.deriv_differentiableAt ν h),
    SpaceTime.deriv_const_mul_at ν _ (SpaceTime.deriv_differentiableAt μ h),
    SpaceTime.deriv_comm_at μ ν h, sub_self]

/-- A linearized gauge transformation preserves every component of the Riemann tensor. -/
lemma linearizedRiemann_gaugeTransform {P : MetricPerturbation d} {x : SpaceTime d}
    (hP : P.IsC2At x) (hξ : ∀ i : Fin 1 ⊕ Fin d, ContDiff ℝ 3 (fun z => ξ z i))
    (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    linearizedRiemann (P.gaugeTransform ξ) x ρ σ μ ν = linearizedRiemann P x ρ σ μ ν := by
  rw [MetricPerturbation.gaugeTransform,
    linearizedRiemann_add hP (MetricPerturbation.pureGauge_isC2At hξ x),
    linearizedRiemann_pureGauge hξ, add_zero]

end GeneralRelativity.Metrics.Linearized
