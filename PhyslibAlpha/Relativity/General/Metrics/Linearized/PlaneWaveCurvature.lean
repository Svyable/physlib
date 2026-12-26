/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Linearized.PlaneWave
public import PhyslibAlpha.Relativity.General.Metrics.Linearized.RiemannCurv

/-!
# Linearized curvature of a plane gravitational wave

The curvature factors into polarization, propagation and the second profile derivative.

## i. Overview

The derivative of each component contributes the covector of retarded time.
The first derivative of the profile occurs in the connection and the second in
curvature. The formula works for a general twice continuously differentiable
profile, including a pulse with no periodicity assumption.

## ii. Key results

- `linearizedRiemann_eq` computes all curvature components.
- `tidal_eq` computes the mixed components `Rⁱ₀ⱼ₀` in the coordinate frame.

## iii. Table of contents

- A. Polarization and propagation
- B. Connection and curvature

## iv. References

* Direct calculation for the plane waves defined in `Linearized.PlaneWave`.
-/

@[expose] public section

namespace GeneralRelativity.Metrics.Linearized.PlaneWave

open scoped SpaceTime

open TensorSpecies Tensor realLorentzTensor

local notation "Idx" => Fin 1 ⊕ Fin 3
local notation "τ" => (Sum.inl 0 : Idx)
local notation "sp" => (Sum.inr : Fin 3 → Idx)

/-!
## A. Polarization and propagation
-/

/-- Constant transverse polarization tensor of the wave. -/
def polarization (W : PlaneWave) (i j : Idx) : ℝ :=
  if i = sp 0 ∧ j = sp 0 then W.hPlus
  else if i = sp 1 ∧ j = sp 1 then -W.hPlus
  else if (i = sp 0 ∧ j = sp 1) ∨ (i = sp 1 ∧ j = sp 0) then W.hCross
  else 0

/-- The covector of the retarded time coordinate. -/
def waveCovector (i : Idx) : ℝ :=
  (if i = τ then 1 else 0) - (if i = sp 2 then 1 else 0)

variable (W : PlaneWave)

/-- Separate the constant polarization from the common phase. -/
lemma hComp_eq (x : SpaceTime 3) (i j : Idx) :
    W.perturbation.hComp x i j = W.polarization i j * W.phase x := by
  simp [perturbation, MetricPerturbation.hComp, CoordinateMetric.covTensorOfComp_basis_repr,
    polarization, ite_mul]

private lemma phase_deriv {f : ℝ → ℝ} (h : Differentiable ℝ f) (x : SpaceTime 3)
    (i : Idx) (c : ℝ) :
    ∂_ i (fun y => c * f (y τ - y (sp 2))) x =
      c * waveCovector i * deriv f (x τ - x (sp 2)) := by
  have ht := (Lorentz.Vector.coordCLM (d := 3) τ).hasFDerivAt (x := x)
  have hz := (Lorentz.Vector.coordCLM (d := 3) (sp 2)).hasFDerivAt (x := x)
  have hu : HasFDerivAt (fun y : SpaceTime 3 => y τ - y (sp 2))
      (Lorentz.Vector.coordCLM τ - Lorentz.Vector.coordCLM (sp 2)) x := ht.sub hz
  have hf := (h (x τ - x (sp 2))).hasDerivAt.hasFDerivAt.comp x hu
  have hd : DifferentiableAt ℝ (fun y => f (y τ - y (sp 2))) x := hf.differentiableAt
  rw [SpaceTime.deriv_const_mul_at i c hd, SpaceTime.deriv_eq]
  change c * fderiv ℝ (f ∘ (fun y : SpaceTime 3 => y τ - y (sp 2))) x
    (Lorentz.Vector.basis i) = _
  rw [hf.fderiv]
  simp [waveCovector, Lorentz.Vector.coordCLM_apply, Lorentz.Vector.basis_apply, mul_assoc,
    sub_mul, ite_mul]

/-!
## B. Connection and curvature
-/

private lemma connection_eq (h : Differentiable ℝ W.profile) (x : SpaceTime 3)
    (a b c : Idx) :
    linearizedChristoffel W.perturbation x a b c =
      (1 / 2 * minkowskiMatrix a a * (W.polarization c a * waveCovector b +
        W.polarization b a * waveCovector c - W.polarization b c * waveCovector a)) *
        deriv W.profile (x τ - x (sp 2)) := by
  have he (l : Idx) : (CoordinateMetric.minkowski 3).ginvComp x a l = minkowskiMatrix a l :=
    realLorentzTensor.contrMetric_repr_apply_eq_minkowskiMatrix (d := 3) ![a, l]
  simp only [linearizedChristoffel, he, hComp_eq, phase, phase_deriv h]
  rw [Finset.sum_eq_single a]
  · ring
  · intro l _ hl
    rw [minkowskiMatrix.off_diag_zero (Ne.symm hl), zero_mul]
  · simp

/-- Every component of the linearized Riemann tensor of a plane wave. -/
lemma linearizedRiemann_eq (h : ContDiff ℝ 2 W.profile) (x : SpaceTime 3) (a b c e : Idx) :
    linearizedRiemann W.perturbation x a b c e =
      1 / 2 * minkowskiMatrix a a * (W.polarization e a * waveCovector b * waveCovector c -
        W.polarization c a * waveCovector b * waveCovector e -
        W.polarization e b * waveCovector a * waveCovector c +
        W.polarization c b * waveCovector a * waveCovector e) *
        deriv (deriv W.profile) (x τ - x (sp 2)) := by
  have hd : ContDiff ℝ 1 (deriv W.profile) := h.deriv'
  simp only [linearizedRiemann, connection_eq W (h.differentiable (by norm_num)),
    phase_deriv (hd.differentiable (by norm_num))]
  ring

/-- Tidal curvature with the first spatial index raised. In the geodesic deviation
convention with relative acceleration $-R^i{}_{0j0} \xi^j$, this is the curvature factor. -/
lemma tidal_eq (h : ContDiff ℝ 2 W.profile) (x : SpaceTime 3) (i j : Fin 3) :
    linearizedRiemann W.perturbation x (sp i) τ (sp j) τ =
      W.polarization (sp j) (sp i) * deriv (deriv W.profile) (x τ - x (sp 2)) / 2 := by
  rw [linearizedRiemann_eq W h]
  have he (k : Idx) : W.polarization τ k = 0 := by simp [polarization]
  have hf (k : Idx) : W.polarization k τ = 0 := by simp [polarization]
  simp [waveCovector, he, hf]
  ring

end GeneralRelativity.Metrics.Linearized.PlaneWave
