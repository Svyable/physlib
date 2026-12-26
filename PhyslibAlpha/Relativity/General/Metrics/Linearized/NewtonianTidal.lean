/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Linearized.NewtonianPerturbation
public import PhyslibAlpha.Relativity.General.Metrics.Linearized.RicciCurv

/-!
# Tidal curvature of a Newtonian perturbation

The time-space components of linearized curvature recover a spatial Hessian and an isotropic
time-dependent correction.

## i. Overview

The background matrix in Physlib has signature `(+,-,…,-)`. With the library convention
`h = -2 Φ I`, the spatial connection component `Γⁱ₀₀` is minus the spatial derivative of `Φ`.
Consequently the tidal block `Rⁱ₀ⱼ₀` is minus the spatial Hessian for a static field.
When the potential varies in time, each diagonal entry acquires the same extra term.
These are coordinate identities to first order in the metric perturbation. The curvature
identities use Lean's total derivatives. For a classical tidal field take a twice continuously
differentiable potential, as in the symmetry result.

## ii. Key results

- `linearizedRiemann_newtonian_tidal` computes the entire tidal block.
- `linearizedRicci_newtonian_time` contracts the block to the time component of Ricci curvature.

## iii. Table of contents

- A. Spatial connection components
- B. Tidal curvature and its trace

## iv. References

* The calculation follows directly from `newtonianPerturbation` and `linearizedRiemann`.
-/

@[expose] public section

namespace GeneralRelativity.Metrics.Linearized

open TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

variable {d : ℕ} {Φ : SpaceTime d → ℝ}

/-!
## A. Spatial connection components
-/

private lemma spatialRow (x : SpaceTime d) (i : Fin d) (l : Fin 1 ⊕ Fin d) :
    (CoordinateMetric.minkowski d).ginvComp x (.inr i) l =
      minkowskiMatrix (.inr i) l := by
  change (Tensor.basis _).repr (contrMetric d) ![Sum.inr i, l] = _
  rw [realLorentzTensor.contrMetric_repr_apply_eq_minkowskiMatrix]
  rfl

private lemma spatialConnection (P : MetricPerturbation d) (x : SpaceTime d)
    (i : Fin d) (μ ν : Fin 1 ⊕ Fin d) :
    linearizedChristoffel P x (.inr i) μ ν =
      -(1 / 2) * (∂_ μ (fun z => P.hComp z ν (.inr i)) x +
        ∂_ ν (fun z => P.hComp z μ (.inr i)) x -
        ∂_ (.inr i) (fun z => P.hComp z μ ν) x) := by
  simp only [linearizedChristoffel, spatialRow]
  rw [Finset.sum_eq_single (Sum.inr i)]
  · rw [minkowskiMatrix.inr_i_inr_i]
    ring
  · intro l _ hl
    rw [minkowskiMatrix.off_diag_zero (Ne.symm hl), zero_mul]
  · simp

/-- The spatial connection with two time indices is minus the potential gradient. -/
lemma linearizedChristoffel_newtonian_time (hΦ : Differentiable ℝ Φ)
    (x : SpaceTime d) (i : Fin d) :
    linearizedChristoffel (newtonianPerturbation Φ) x (.inr i) (.inl 0) (.inl 0) =
      -∂_ (.inr i) Φ x := by
  rw [spatialConnection]
  simp only [newtonianPerturbation_hComp_self,
    newtonianPerturbation_hComp_of_ne Φ _
      (show (Sum.inl 0 : Fin 1 ⊕ Fin d) ≠ .inr i by simp),
    SpaceTime.deriv_const_at, SpaceTime.deriv_const_mul_at _ _ (hΦ x)]
  ring

/-- The spatial connection with one time index is a scalar matrix. -/
lemma linearizedChristoffel_newtonian_mixed (hΦ : Differentiable ℝ Φ)
    (x : SpaceTime d) (i j : Fin d) :
    linearizedChristoffel (newtonianPerturbation Φ) x (.inr i) (.inr j) (.inl 0) =
      if i = j then ∂_ (.inl 0) Φ x else 0 := by
  rw [spatialConnection]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left (rfl : i = i)]
    simp only [newtonianPerturbation_hComp_self,
      newtonianPerturbation_hComp_of_ne Φ _
        (show (Sum.inl 0 : Fin 1 ⊕ Fin d) ≠ .inr i by simp),
      newtonianPerturbation_hComp_of_ne Φ _
        (show (Sum.inr i : Fin 1 ⊕ Fin d) ≠ .inl 0 by simp),
      SpaceTime.deriv_const_at, SpaceTime.deriv_const_mul_at _ _ (hΦ x)]
    ring
  · have hji : (Sum.inr j : Fin 1 ⊕ Fin d) ≠ .inr i :=
      fun e => hij (Sum.inr.inj e).symm
    simp only [ite_eq_right hij, newtonianPerturbation_hComp_of_ne Φ _ hji,
      newtonianPerturbation_hComp_of_ne Φ _
        (show (Sum.inl 0 : Fin 1 ⊕ Fin d) ≠ .inr i by simp),
      newtonianPerturbation_hComp_of_ne Φ _
        (show (Sum.inr j : Fin 1 ⊕ Fin d) ≠ .inl 0 by simp),
      SpaceTime.deriv_const_at]
    ring

/-!
## B. Tidal curvature and its trace
-/

/-- The temporal correction to the negative spatial Hessian is purely diagonal. -/
lemma linearizedRiemann_newtonian_tidal (hΦ : Differentiable ℝ Φ)
    (x : SpaceTime d) (i j : Fin d) :
    linearizedRiemann (newtonianPerturbation Φ) x (.inr i) (.inl 0) (.inr j) (.inl 0) =
      -∂_ (.inr j) (∂_ (.inr i) Φ) x -
        if i = j then ∂_ (.inl 0) (∂_ (.inl 0) Φ) x else 0 := by
  simp only [linearizedRiemann, linearizedChristoffel_newtonian_time hΦ,
    linearizedChristoffel_newtonian_mixed hΦ, SpaceTime.deriv_neg_at]
  by_cases hij : i = j <;> simp [hij, SpaceTime.deriv_const_at]

/-- The tidal block is symmetric wherever the potential is twice continuously differentiable. -/
lemma linearizedRiemann_newtonian_tidal_symm (hΦ : Differentiable ℝ Φ)
    {x : SpaceTime d} (hx : ContDiffAt ℝ 2 Φ x) (i j : Fin d) :
    linearizedRiemann (newtonianPerturbation Φ) x (.inr i) (.inl 0) (.inr j) (.inl 0) =
      linearizedRiemann (newtonianPerturbation Φ) x (.inr j) (.inl 0) (.inr i) (.inl 0) := by
  rw [linearizedRiemann_newtonian_tidal hΦ, linearizedRiemann_newtonian_tidal hΦ,
    SpaceTime.deriv_comm_at (.inr j) (.inr i) hx]
  by_cases h : i = j
  · subst j
    rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- Subtracting two diagonal tidal readings cancels the temporal correction even for a
time-dependent potential. -/
lemma linearizedRiemann_newtonian_diagonal_sub (hΦ : Differentiable ℝ Φ)
    (x : SpaceTime d) (i j : Fin d) :
    linearizedRiemann (newtonianPerturbation Φ) x (.inr i) (.inl 0) (.inr i) (.inl 0) -
      linearizedRiemann (newtonianPerturbation Φ) x (.inr j) (.inl 0) (.inr j) (.inl 0) =
      ∂_ (.inr j) (∂_ (.inr j) Φ) x - ∂_ (.inr i) (∂_ (.inr i) Φ) x := by
  rw [linearizedRiemann_newtonian_tidal hΦ, linearizedRiemann_newtonian_tidal hΦ,
    ite_eq_left (rfl : i = i), ite_eq_left (rfl : j = j)]
  ring

/-- The time component of the Ricci tensor is the negative spatial Laplacian minus one
second time derivative per spatial dimension. -/
lemma linearizedRicci_newtonian_time (hΦ : Differentiable ℝ Φ) (x : SpaceTime d) :
    linearizedRicci (newtonianPerturbation Φ) x (.inl 0) (.inl 0) =
      -(∑ i : Fin d, ∂_ (.inr i) (∂_ (.inr i) Φ) x) -
        (d : ℝ) * ∂_ (.inl 0) (∂_ (.inl 0) Φ) x := by
  rw [linearizedRicci, Fintype.sum_sum_type, Fin.sum_univ_one]
  have hzero : linearizedRiemann (newtonianPerturbation Φ) x
      (.inl 0) (.inl 0) (.inl 0) (.inl 0) = 0 := by
    unfold linearizedRiemann
    exact sub_self _
  simp [hzero, linearizedRiemann_newtonian_tidal hΦ, Finset.sum_sub_distrib]

end GeneralRelativity.Metrics.Linearized
