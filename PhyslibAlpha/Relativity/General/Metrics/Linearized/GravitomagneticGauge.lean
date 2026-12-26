/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Linearized.GaugeInvariance
public import PhyslibAlpha.Relativity.General.Metrics.Linearized.GravitomagneticTidal

/-!
# Gauge freedom in a gravitomagnetic gradient

A cubic displacement can prescribe one spatial derivative of the time-column curl while
preserving every component of linearized curvature.

## i. Overview

For distinct spatial indices `j,k`, put `ξₖ = a t xⱼ²` and set the other components to zero.
This changes `∂ⱼ C(0,j,k)` by `2a`. The spatial metric changes as well, and its contribution
to the mixed curvature cancels this change exactly. The example concerns general gauges.
It does not preserve the assumption that the spatial block is stationary.

## ii. Key results

- `exists_gaugeTransform_prescribed_gradient` realizes any chosen value of one gradient
  component at a point while preserving curvature wherever the perturbation is smooth.
- `pureGauge_gradient` computes the change starting from flat spacetime.

## iii. Table of contents

- A. A cubic displacement
- B. Prescribing the gradient at fixed curvature

## iv. References

* Direct calculation using `MetricPerturbation.pureGauge` and `MetricPerturbation.columnCurl`.
-/

@[expose] public section

namespace GeneralRelativity.Metrics.Linearized

open scoped SpaceTime

variable {d : ℕ} {j k : Fin d}

/-!
## A. A cubic displacement
-/

/-- A displacement along axis `k`, linear in time and quadratic along axis `j`. -/
noncomputable def cubicDisplacement (j k : Fin d) (a : ℝ) (y : SpaceTime d) : SpaceTime d :=
  (y (.inl 0) * (a * (y (.inr j) * y (.inr j)))) • Lorentz.Vector.basis (.inr k)

/-- The displacement has smooth components through order three. -/
lemma cubicDisplacement_contDiff (j k : Fin d) (a : ℝ) (μ : Fin 1 ⊕ Fin d) :
    ContDiff ℝ 3 (fun y => cubicDisplacement j k a y μ) := by
  have ht := SpaceTime.contDiff_coord (d := d) (.inl 0) 3
  have hj := SpaceTime.contDiff_coord (.inr j) 3
  simp only [cubicDisplacement, Lorentz.Vector.apply_smul]
  exact (ht.mul (contDiff_const.mul (hj.mul hj))).mul contDiff_const

private lemma cubic_parallel (hjk : j ≠ k) (a : ℝ) (x : SpaceTime d) :
    (MetricPerturbation.pureGauge (cubicDisplacement j k a)).hComp x (.inr j) (.inl 0) = 0 := by
  simp [MetricPerturbation.pureGauge_hComp, cubicDisplacement, Lorentz.Vector.apply_smul,
    Lorentz.Vector.basis_apply, Ne.symm hjk, SpaceTime.deriv_const_at]

private lemma cubic_transverse (j k : Fin d) (a : ℝ) (x : SpaceTime d) :
    (MetricPerturbation.pureGauge (cubicDisplacement j k a)).hComp x (.inr k) (.inl 0) =
      a * (x (.inr j) * x (.inr j)) := by
  have ht := SpaceTime.differentiableAt_coord (.inl 0) x
  have hj := SpaceTime.differentiableAt_coord (.inr j) x
  have hs : DifferentiableAt ℝ (fun y : SpaceTime d => y (.inr j) * y (.inr j)) x := hj.mul hj
  have ha : DifferentiableAt ℝ (fun y : SpaceTime d => a * (y (.inr j) * y (.inr j))) x :=
    hs.const_mul a
  simp [MetricPerturbation.pureGauge_hComp, cubicDisplacement, Lorentz.Vector.apply_smul,
    Lorentz.Vector.basis_apply, SpaceTime.deriv_const_at]
  rw [SpaceTime.deriv_mul_at _ ht ha, SpaceTime.deriv_const_mul_at _ a hs,
    SpaceTime.deriv_mul_at _ hj hj]
  simp [SpaceTime.deriv_apply_self]

private lemma quadratic_second (j : Fin d) (a : ℝ) (x : SpaceTime d) :
    ∂_ (.inr j) (∂_ (.inr j) (fun y : SpaceTime d => a * (y (.inr j) * y (.inr j)))) x =
      2 * a := by
  have h : ∂_ (.inr j) (fun y : SpaceTime d => a * (y (.inr j) * y (.inr j))) =
      fun y => (2 * a) * y (.inr j) := by
    funext y
    have hj := SpaceTime.differentiableAt_coord (.inr j) y
    have hs : DifferentiableAt ℝ (fun z : SpaceTime d => z (.inr j) * z (.inr j)) y :=
      hj.mul hj
    rw [SpaceTime.deriv_const_mul_at _ a hs, SpaceTime.deriv_mul_at _ hj hj]
    simp [SpaceTime.deriv_apply_self]
    ring
  rw [h, SpaceTime.deriv_const_mul_at _ _ (SpaceTime.differentiableAt_coord (.inr j) x)]
  simp [SpaceTime.deriv_apply_self]

/-- The time-column curl gradient can be nonzero even in a pure gauge. -/
lemma pureGauge_gradient (hjk : j ≠ k) (a : ℝ) (x : SpaceTime d) :
    ∂_ (.inr j) ((MetricPerturbation.pureGauge (cubicDisplacement j k a)).columnCurl
      (.inl 0) j k) x = 2 * a := by
  rw [MetricPerturbation.deriv_columnCurl
    (MetricPerturbation.pureGauge_isC2At (cubicDisplacement_contDiff j k a) x)]
  have hz : ∂_ (.inr k) (fun _ : SpaceTime d => (0 : ℝ)) = fun _ => (0 : ℝ) :=
    funext fun y => SpaceTime.deriv_const_at _ _ y
  simp only [cubic_parallel hjk, cubic_transverse, quadratic_second, hz]
  rw [SpaceTime.deriv_const_at, sub_zero]

/-!
## B. Prescribing the gradient at fixed curvature
-/

private lemma gradient_add_cubic {P : MetricPerturbation d} {x : SpaceTime d}
    (hP : P.IsC2At x) (hjk : j ≠ k) (a : ℝ) :
    ∂_ (.inr j) ((P.gaugeTransform (cubicDisplacement j k a)).columnCurl (.inl 0) j k) x =
      ∂_ (.inr j) (P.columnCurl (.inl 0) j k) x + 2 * a := by
  have hQ := MetricPerturbation.pureGauge_isC2At (cubicDisplacement_contDiff j k a) x
  have hsum : (P.gaugeTransform (cubicDisplacement j k a)).IsC2At x := by
    intro μ ν
    simp only [MetricPerturbation.gaugeTransform, MetricPerturbation.add_hComp]
    exact (hP μ ν).add (hQ μ ν)
  rw [MetricPerturbation.deriv_columnCurl hsum, MetricPerturbation.deriv_columnCurl hP]
  simp only [MetricPerturbation.gaugeTransform, MetricPerturbation.add_hComp,
    cubic_parallel hjk, add_zero]
  rw [SpaceTime.deriv_deriv_add_at (.inr j) (hP (.inr k) (.inl 0)) (hQ (.inr k) (.inl 0))]
  simp only [cubic_transverse, quadratic_second]
  ring

/-- For any prescribed reading, a smooth gauge realizes that reading at the observation point
without changing any component of linearized curvature anywhere the perturbation is C². -/
lemma exists_gaugeTransform_prescribed_gradient {P : MetricPerturbation d} {x : SpaceTime d}
    (hP : P.IsC2At x) (hjk : j ≠ k) (r : ℝ) :
    ∃ ξ : SpaceTime d → SpaceTime d, (∀ μ, ContDiff ℝ 3 (fun y => ξ y μ)) ∧
      ∂_ (.inr j) ((P.gaugeTransform ξ).columnCurl (.inl 0) j k) x = r ∧
      ∀ y, P.IsC2At y → ∀ ρ σ μ ν, linearizedRiemann (P.gaugeTransform ξ) y ρ σ μ ν =
        linearizedRiemann P y ρ σ μ ν := by
  let a := (r - ∂_ (.inr j) (P.columnCurl (.inl 0) j k) x) / 2
  refine ⟨cubicDisplacement j k a, cubicDisplacement_contDiff j k a, ?_,
    fun _ hy => linearizedRiemann_gaugeTransform hy (cubicDisplacement_contDiff j k a)⟩
  rw [gradient_add_cubic hP hjk]
  unfold a
  ring

end GeneralRelativity.Metrics.Linearized
