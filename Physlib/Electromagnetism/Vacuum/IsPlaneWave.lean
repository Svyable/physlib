/-
Copyright (c) 2025 Zhi Kai Pong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhi Kai Pong, Joseph Tooby-Smith
-/
module

public import Mathlib.Analysis.Analytic.Uniqueness
public import Physlib.ClassicalMechanics.WaveEquation.Basic
public import Physlib.Electromagnetism.Dynamics.IsExtrema
/-!

# Electromagnetic wave equation

## i. Overview

In this module we define a proposition `IsPlaneWave` on electromagnetic potentials
which is true if the potential corresponds to a plane wave.
From this we derive various properties of plane waves including
the orthogonality of the electric field, magnetic field and direction of propagation,
in general dimensions.

## ii. Key results

- `IsPlaneWave` : The proposition defining plane waves.
- `IsPlaneWave.electricFunction` : The electric function corresponding to a plane wave.
- `IsPlaneWave.magneticFunction` : The magnetic function corresponding to a plane wave.
- `IsPlaneWave.magneticFieldMatrix_eq_propogator_cross_electricField` :
    The magnetic field expressed in terms of the electric field and direction of propagation.
- `IsPlaneWave.electricField_eq_propogator_cross_magneticFieldMatrix` :
    The electric field expressed in terms of the magnetic field and direction of propagation.

## iii. Table of contents

- A. The property of being a plane wave
  - A.1. The electric and magnetic functions from a plane wave
    - A.1.1. Electric function and magnetic function in terms of E and B fields
    - A.1.2. Uniqueness of the electric function
    - A.1.3. Uniqueness of the magnetic function
  - A.2. Differentiability conditions
  - A.3. Time derivative of electric and magnetic fields of a plane wave
  - A.4. Space derivative of electric and magnetic fields of a plane wave
  - A.5. Space derivative in terms of time derivative
- B. The magnetic field in terms of the electric field
  - B.1. Time derivative of the magnetic field in terms of electric field
  - B.2. Space derivative of the magnetic field in terms of electric field
  - B.3. Magnetic field equal propogator cross electric field up to constant
- C. The electric field in terms of the magnetic field
  - C.1. The time derivative of the electric field in terms of magnetic field
  - C.2. The space derivative of the electric field in terms of magnetic field
  - C.3. Electric field equal propogator cross magnetic field up to constant
- D. Recovering the propagation direction from two events
- E. Reconstruction without a known direction

## iv. References

* None.
-/

@[expose] public section

namespace Electromagnetism

open Space Module
open Time
open ClassicalMechanics

open Matrix
/-!

## A. The property of being a plane wave
-/
namespace ElectromagneticPotential
open InnerProductSpace

/-- The proposition on a electromagnetic potential which is true if
  it corresponds to a plane wave. -/
def IsPlaneWave {d : ℕ} (𝓕 : FreeSpace)
    (A : ElectromagneticPotential d) (s : Direction d) : Prop :=
  (∃ E₀, A.electricField 𝓕.c = planeWave E₀ 𝓕.c s) ∧
  (∃ (B₀ : ℝ → Fin d × Fin d → ℝ), ∀ t x, A.magneticFieldMatrix 𝓕.c t x =
    B₀ (⟪x, s.unit⟫_ℝ - 𝓕.c * t))
namespace IsPlaneWave
/-!

### A.1. The electric and magnetic functions from a plane wave
-/

/-- The corresponding electric field function from `ℝ` to `EuclideanSpace ℝ (Fin d)`
  of a plane wave. -/
noncomputable def electricFunction {d : ℕ} {𝓕 : FreeSpace}
    {A : ElectromagneticPotential d} {s : Direction d}
    (hA : IsPlaneWave 𝓕 A s) : ℝ → EuclideanSpace ℝ (Fin d) :=
  Classical.choose hA.1

lemma electricField_eq_electricFunction {d : ℕ} {𝓕 : FreeSpace}
    {A : ElectromagneticPotential d} {s : Direction d}
    (P : IsPlaneWave 𝓕 A s) (t : Time) (x : Space d) :
    A.electricField 𝓕.c t x =
    P.electricFunction (⟪x, s.unit⟫_ℝ - 𝓕.c * t) :=
  congrFun (congrFun (Classical.choose_spec P.1) t) x

/-- The corresponding magnetic field function from `ℝ` to
  `Fin d × Fin d → ℝ` of a plane wave. -/
noncomputable def magneticFunction {d : ℕ} {𝓕 : FreeSpace}
    {A : ElectromagneticPotential d} {s : Direction d}
    (hA : IsPlaneWave 𝓕 A s) : ℝ → Fin d × Fin d → ℝ :=
  Classical.choose hA.2

lemma magneticFieldMatrix_eq_magneticFunction {d : ℕ}
    {𝓕 : FreeSpace} {A : ElectromagneticPotential d} {s : Direction d}
    (P : IsPlaneWave 𝓕 A s) (t : Time) (x : Space d) :
    A.magneticFieldMatrix 𝓕.c t x =
    P.magneticFunction (⟪x, s.unit⟫_ℝ - 𝓕.c * t) :=
  Classical.choose_spec P.2 t x

/-!

#### A.1.1. Electric function and magnetic function in terms of E and B fields

-/

lemma electricFunction_eq_electricField {d : ℕ}
    {𝓕 : FreeSpace} {A : ElectromagneticPotential d}
    {s : Direction d} (P : IsPlaneWave 𝓕 A s) :
    P.electricFunction = fun u =>
    A.electricField 𝓕.c ⟨(- u)/𝓕.c.1⟩ (0 : Space d) := by
  funext u
  rw [P.electricField_eq_electricFunction, inner_zero_left, zero_sub]
  congr 1
  field_simp

lemma magneticFunction_eq_magneticFieldMatrix {d : ℕ}
    {𝓕 : FreeSpace} {A : ElectromagneticPotential d}
    {s : Direction d} (P : IsPlaneWave 𝓕 A s) :
    P.magneticFunction = fun u =>
    A.magneticFieldMatrix 𝓕.c ⟨(- u)/𝓕.c.1⟩ (0 : Space d) := by
  funext u
  rw [P.magneticFieldMatrix_eq_magneticFunction, inner_zero_left, zero_sub]
  congr 1
  field_simp

/-!

#### A.1.2. Uniqueness of the electric function

-/

lemma electricFunction_unique {d : ℕ} {𝓕 : FreeSpace}
    {A : ElectromagneticPotential d} {s : Direction d}
    (P : IsPlaneWave 𝓕 A s) (E1 : ℝ → EuclideanSpace ℝ (Fin d))
    (hE₁ : A.electricField 𝓕.c = planeWave E1 𝓕.c s) :
    E1 = P.electricFunction := by
  funext x
  obtain ⟨t, rfl⟩ : ∃ t, x = ⟪0, s.unit⟫_ℝ - 𝓕.c * t := by use (- x/𝓕.c); field_simp; simp
  rw [← P.electricField_eq_electricFunction, hE₁]
  rfl

/-!

#### A.1.3. Uniqueness of the magnetic function

-/

lemma magneticFunction_unique {d : ℕ} {𝓕 : FreeSpace}
    {A : ElectromagneticPotential d} {s : Direction d}
    (P : IsPlaneWave 𝓕 A s)
    (B1 : ℝ → Fin d × Fin d → ℝ)
    (hB₁ : ∀ t x, A.magneticFieldMatrix 𝓕.c t x =
      B1 (⟪x, s.unit⟫_ℝ - 𝓕.c * t)) :
    B1 = P.magneticFunction := by
  funext x
  obtain ⟨t, rfl⟩ : ∃ t, x = ⟪0, s.unit⟫_ℝ - 𝓕.c * t := by use (- x/𝓕.c); field_simp; simp
  rw [← P.magneticFieldMatrix_eq_magneticFunction, hB₁]

/-!

### A.2. Differentiability conditions

-/

lemma electricFunction_differentiable {d : ℕ}
    {𝓕 : FreeSpace} {A : ElectromagneticPotential d}
    {s : Direction d} (P : IsPlaneWave 𝓕 A s) (hA : ContDiff ℝ 2 A) :
    Differentiable ℝ P.electricFunction := by
  rw [electricFunction_eq_electricField]
  change Differentiable ℝ (↿(electricField 𝓕.c A) ∘ fun u => ({ val := -u / 𝓕.c.val }, 0))
  apply Differentiable.comp (by fun_prop)
  refine Differentiable.prodMk ?_ ?_
  · change Differentiable ℝ (Time.toRealCLE.symm ∘ fun u => -u / 𝓕.c.val)
    fun_prop
  · fun_prop

lemma magneticFunction_differentiable {d : ℕ}
    {𝓕 : FreeSpace} {A : ElectromagneticPotential d}
    {s : Direction d} (P : IsPlaneWave 𝓕 A s) (hA : ContDiff ℝ 2 A)
    (ij : Fin d × Fin d) :
    Differentiable ℝ (fun u => P.magneticFunction u ij) := by
  rw [magneticFunction_eq_magneticFieldMatrix]
  simp only
  change Differentiable ℝ (↿(fun t x => A.magneticFieldMatrix 𝓕.c t x ij) ∘
    fun u => ({ val := -u / 𝓕.c.val }, 0))
  apply (magneticFieldMatrix_differentiable A hA ij).comp
  refine Differentiable.prodMk ?_ ?_
  · change Differentiable ℝ (Time.toRealCLE.symm ∘ fun u => -u / 𝓕.c.val)
    fun_prop
  · fun_prop

/-!

### A.3. Time derivative of electric and magnetic fields of a plane wave

-/

lemma electricField_time_deriv {d : ℕ}
    {𝓕 : FreeSpace} {A : ElectromagneticPotential d}
    {s : Direction d} (P : IsPlaneWave 𝓕 A s) (hA : ContDiff ℝ 2 A) (t : Time)
    (x : Space d) :
    ∂ₜ (A.electricField 𝓕.c · x) t = - 𝓕.c.val •
    fderiv ℝ P.electricFunction (⟪x, s.unit⟫_ℝ - 𝓕.c.val * t.val) 1 := by
  have h : A.electricField 𝓕.c = planeWave P.electricFunction 𝓕.c.val s :=
    Classical.choose_spec P.1
  rw [h, planeWave_time_deriv (P.electricFunction_differentiable hA)]
  simp [planeWave_eq]

lemma magneticFieldMatrix_time_deriv {d : ℕ}
    {𝓕 : FreeSpace} {A : ElectromagneticPotential d}
    {s : Direction d} (P : IsPlaneWave 𝓕 A s) (hA : ContDiff ℝ 2 A) (t : Time)
    (x : Space d) (i j : Fin d) :
    ∂ₜ (A.magneticFieldMatrix 𝓕.c · x (i, j)) t = - 𝓕.c.val •
    fderiv ℝ (fun u => P.magneticFunction u (i, j)) (⟪x, s.unit⟫_ℝ - 𝓕.c.val * t.val) 1 := by
  conv_lhs =>
    enter [1, t]
    rw [P.magneticFieldMatrix_eq_magneticFunction]
  rw [Time.deriv_eq]
  change fderiv ℝ ((fun u => P.magneticFunction u (i, j)) ∘
    fun t => ⟪x, s.unit⟫_ℝ - 𝓕.c.val * t.val) t 1 = _
  rw [fderiv_comp _ (magneticFunction_differentiable P hA (i, j)).differentiableAt (by fun_prop),
    fderiv_fun_sub (by fun_prop) (by fun_prop), fderiv_const_mul (by fun_prop)]
  simp [Time.fderiv_val]

/-!

### A.4. Space derivative of electric and magnetic fields of a plane wave

-/

lemma electricField_space_deriv {d : ℕ}
    {𝓕 : FreeSpace} {A : ElectromagneticPotential d}
    {s : Direction d} (P : IsPlaneWave 𝓕 A s) (hA : ContDiff ℝ 2 A) (t : Time)
    (x : Space d) (i : Fin d) :
    ∂[i] (A.electricField 𝓕.c t ·) x = s.unit i •
    fderiv ℝ P.electricFunction (⟪x, s.unit⟫_ℝ - 𝓕.c.val * t.val) 1 := by
  have h : A.electricField 𝓕.c = planeWave P.electricFunction 𝓕.c.val s :=
    Classical.choose_spec P.1
  rw [h]
  simp only [planeWave_space_deriv (P.electricFunction_differentiable hA)]
  simp [planeWave_eq]

lemma magneticFieldMatrix_space_deriv {d : ℕ}
    {𝓕 : FreeSpace} {A : ElectromagneticPotential d}
    {s : Direction d} (P : IsPlaneWave 𝓕 A s) (hA : ContDiff ℝ 2 A) (t : Time)
    (x : Space d) (i j : Fin d) (k : Fin d) :
    ∂[k] (A.magneticFieldMatrix 𝓕.c t · (i, j)) x = s.unit k •
    fderiv ℝ (fun u => P.magneticFunction u (i, j))
      (⟪x, s.unit⟫_ℝ - 𝓕.c.val * t.val) 1 := by
  conv_lhs =>
    enter [2, t]
    rw [P.magneticFieldMatrix_eq_magneticFunction]
  rw [Space.deriv_eq_fderiv_basis]
  change fderiv ℝ ((fun u => P.magneticFunction u (i, j)) ∘
    fun x => ⟪x, s.unit⟫_ℝ - 𝓕.c.val * t.val) x _ = _
  rw [fderiv_comp _ (magneticFunction_differentiable P hA (i, j)).differentiableAt (by fun_prop),
    fderiv_fun_sub (by fun_prop) (by fun_prop)]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, fderiv_eq_smul_deriv, smul_eq_mul,
    one_mul, mul_eq_mul_right_iff, fderiv_fun_const, sub_zero]
  rw [← Space.deriv_eq_fderiv_basis]
  simp only [deriv_inner_left, true_or]

/-!

### A.5. Space derivative in terms of time derivative
-/

lemma electricField_space_deriv_eq_time_deriv {d : ℕ} {𝓕 : FreeSpace}
    {A : ElectromagneticPotential d}
    {s : Direction d} (P : IsPlaneWave 𝓕 A s) (hA : ContDiff ℝ 2 A) (t : Time)
    (x : Space d) (i : Fin d) (k : Fin d) :
    ∂[k] (A.electricField 𝓕.c t · i) x = - (s.unit k / 𝓕.c.val) •
    ∂ₜ (A.electricField 𝓕.c · x i) t := by
  rw [Space.deriv_euclid, IsPlaneWave.electricField_space_deriv P hA t x k, Time.deriv_euclid,
    IsPlaneWave.electricField_time_deriv P hA t x]
  simp only [fderiv_eq_smul_deriv, one_smul, PiLp.smul_apply, smul_eq_mul, neg_mul, mul_neg,
    neg_neg]
  field_simp
  all_goals fun_prop

lemma magneticFieldMatrix_space_deriv_eq_time_deriv {d : ℕ}
    {𝓕 : FreeSpace} {A : ElectromagneticPotential d}
    {s : Direction d} (P : IsPlaneWave 𝓕 A s) (hA : ContDiff ℝ 2 A) (t : Time)
    (x : Space d) (i j : Fin d) (k : Fin d) :
    ∂[k] (A.magneticFieldMatrix 𝓕.c t · (i, j)) x = - (s.unit k / 𝓕.c.val) •
    ∂ₜ (A.magneticFieldMatrix 𝓕.c · x (i, j)) t := by
  rw [IsPlaneWave.magneticFieldMatrix_space_deriv P hA t x i j k,
    IsPlaneWave.magneticFieldMatrix_time_deriv P hA t x i j]
  simp only [fderiv_eq_smul_deriv, smul_eq_mul, one_mul, neg_mul, mul_neg, neg_neg]
  field_simp

/-!

## B. The magnetic field in terms of the electric field

-/

/-!

### B.1. Time derivative of the magnetic field in terms of electric field

-/
open ContDiff

lemma time_deriv_magneticFieldMatrix_eq_electricField_mul_propogator {d : ℕ}
    {𝓕 : FreeSpace} {A : ElectromagneticPotential d}
    {s : Direction d} (P : IsPlaneWave 𝓕 A s) (hA : ContDiff ℝ 2 A)
    (t : Time) (x : Space d) (i j : Fin d) :
    ∂ₜ (A.magneticFieldMatrix 𝓕.c · x (i, j)) t =
    ∂ₜ (fun t => s.unit j / 𝓕.c * A.electricField 𝓕.c t x i
    - s.unit i / 𝓕.c * A.electricField 𝓕.c t x j) t := by
  have he : ∀ k, DifferentiableAt ℝ (fun t => A.electricField 𝓕.c t x k) t :=
    fun k => by apply Differentiable.differentiableAt; fun_prop
  rw [time_deriv_magneticFieldMatrix A hA, P.electricField_space_deriv_eq_time_deriv hA,
    P.electricField_space_deriv_eq_time_deriv hA]
  conv_rhs =>
    rw [Time.deriv_eq, fderiv_fun_sub ((he i).const_mul _) ((he j).const_mul _),
      fderiv_const_mul (he i), fderiv_const_mul (he j)]
  simp [← Time.deriv_eq]
  field_simp
  ring

/-!

### B.2. Space derivative of the magnetic field in terms of electric field

-/

lemma space_deriv_magneticFieldMatrix_eq_electricField_mul_propogator {d : ℕ}
    {𝓕 : FreeSpace} {A : ElectromagneticPotential d}
    {s : Direction d} (P : IsPlaneWave 𝓕 A s) (hA : ContDiff ℝ 2 A)
    (t : Time) (x : Space d) (i j k : Fin d) :
    ∂[k] (A.magneticFieldMatrix 𝓕.c t · (i, j)) x =
    ∂[k] (fun x => s.unit j / 𝓕.c * A.electricField 𝓕.c t x i
    - s.unit i / 𝓕.c * A.electricField 𝓕.c t x j) x := by
  rw [P.magneticFieldMatrix_space_deriv_eq_time_deriv hA,
    P.time_deriv_magneticFieldMatrix_eq_electricField_mul_propogator hA,
    Space.deriv_eq_fderiv_basis, fderiv_fun_sub, fderiv_const_mul, fderiv_const_mul]
  simp [← Space.deriv_eq_fderiv_basis]
  rw [Time.deriv_eq, fderiv_fun_sub, fderiv_const_mul, fderiv_const_mul]
  simp [← Time.deriv_eq]
  rw [P.electricField_space_deriv_eq_time_deriv hA, P.electricField_space_deriv_eq_time_deriv hA]
  simp only [smul_eq_mul, neg_mul, mul_neg, sub_neg_eq_add]
  field_simp
  ring
  all_goals apply Differentiable.differentiableAt
  any_goals apply Differentiable.const_mul
  all_goals fun_prop

/-!

### B.3. Magnetic field equal propogator cross electric field up to constant

-/

lemma magneticFieldMatrix_eq_propogator_cross_electricField {d : ℕ}
    {𝓕 : FreeSpace} {A : ElectromagneticPotential d}
    {s : Direction d} (P : IsPlaneWave 𝓕 A s) (hA : ContDiff ℝ 2 A) (i j : Fin d) :
    ∃ C, ∀ t x, A.magneticFieldMatrix 𝓕.c t x (i, j) =
    1/ 𝓕.c * (s.unit j * A.electricField 𝓕.c t x i -
      s.unit i * A.electricField 𝓕.c t x j) + C := by
  apply Space.equal_up_to_const_of_deriv_eq
  · exact magneticFieldMatrix_differentiable A hA (i, j)
  · fun_prop
  · intro t x
    rw [P.time_deriv_magneticFieldMatrix_eq_electricField_mul_propogator hA t x i j]
    congr
    funext t
    field_simp
  · intro t x k
    rw [P.space_deriv_magneticFieldMatrix_eq_electricField_mul_propogator hA t x i j]
    congr
    funext x
    field_simp

/-- For a known propagation direction, an electric field record along a uniformly
moving trajectory determines the electric field everywhere if the detector moves
through all phases. One magnetic field measurement fixes the constant matrix left
undetermined by the electric field. The conclusion concerns fields only. -/
lemma fields_eq_of_detector_eq {d : ℕ} {𝓕 : FreeSpace}
    {A D : ElectromagneticPotential d} {s : Direction d}
    (P : IsPlaneWave 𝓕 A s) (Q : IsPlaneWave 𝓕 D s)
    (hA : ContDiff ℝ 2 A) (hD : ContDiff ℝ 2 D)
    (x v : Space d) (hv : ⟪v, s.unit⟫_ℝ ≠ 𝓕.c.1)
    (he : ∀ t : Time, A.electricField 𝓕.c t (x + t.val • v) =
      D.electricField 𝓕.c t (x + t.val • v))
    (t₀ : Time) (y : Space d)
    (hb : A.magneticFieldMatrix 𝓕.c t₀ y = D.magneticFieldMatrix 𝓕.c t₀ y) :
    A.electricField 𝓕.c = D.electricField 𝓕.c ∧
      A.magneticFieldMatrix 𝓕.c = D.magneticFieldMatrix 𝓕.c := by
  have hE : A.electricField 𝓕.c = D.electricField 𝓕.c := by
    obtain ⟨f, hf⟩ := P.1
    obtain ⟨g, hg⟩ := Q.1
    rw [hf, hg] at he ⊢
    have hfg : f = g := by
      funext u
      rw [← planeWave_detector_recover f 𝓕.c s x v hv u,
        ← planeWave_detector_recover g 𝓕.c s x v hv u]
      exact he _
    rw [hfg]
  refine ⟨hE, ?_⟩
  funext t z ij
  obtain ⟨i, j⟩ := ij
  obtain ⟨a, ha⟩ := P.magneticFieldMatrix_eq_propogator_cross_electricField hA i j
  obtain ⟨b, hgm⟩ := Q.magneticFieldMatrix_eq_propogator_cross_electricField hD i j
  have h₀ := congrFun hb (i, j)
  rw [ha, hgm, hE] at h₀ ⊢
  rw [add_left_cancel h₀]

/-!

## C. The electric field in terms of the magnetic field

-/
/-!

### C.1. The time derivative of the electric field in terms of magnetic field

-/

lemma time_deriv_electricField_eq_magneticFieldMatrix {d : ℕ}
    {𝓕 : FreeSpace} {A : ElectromagneticPotential d}
    {s : Direction d} (P : IsPlaneWave 𝓕 A s) (hA : ContDiff ℝ ∞ A)
    (h : IsExtrema 𝓕 A 0)
    (t : Time) (x : Space d) (i : Fin d) :
    ∂ₜ (A.electricField 𝓕.c · x i) t =
    ∂ₜ (fun t => 𝓕.c * ∑ j, A.magneticFieldMatrix 𝓕.c t x (i, j) * s.unit j) t := by
  have hA2 : ContDiff ℝ 2 A := hA.of_le ENat.LEInfty.out
  have hBd : ∀ k, Differentiable ℝ (fun t => A.magneticFieldMatrix 𝓕.c t x (i, k)) :=
    fun k => by fun_prop
  rw [Time.deriv_euclid, time_deriv_electricField_of_isExtrema hA 0 _ h t x i]
  simp only [one_div, _root_.mul_inv_rev, LorentzCurrentDensity.currentDensity_zero, Pi.zero_apply,
    PiLp.zero_apply, mul_zero, sub_zero]
  conv_lhs =>
    enter [2, 2, i];
    rw [magneticFieldMatrix_space_deriv_eq_time_deriv P (hA.of_le ENat.LEInfty.out) t x i]
  rw [Time.deriv_eq, fderiv_const_mul]
  simp [← Time.deriv_eq]
  have h1 : ∂ₜ (fun t => ∑ j, A.magneticFieldMatrix 𝓕.c t x (i, j) * s.unit j) t
    = ∑ j, ∂ₜ (A.magneticFieldMatrix 𝓕.c · x (i, j)) t * s.unit j := by
    rw [Time.deriv_eq, fderiv_fun_sum]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    conv_lhs =>
      enter [2, k]
      rw [fderiv_mul_const (hBd _).differentiableAt]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    congr
    funext i
    ring_nf
    rfl
    · intro k _
      apply DifferentiableAt.mul_const
      exact (hBd k).differentiableAt

  rw [h1, Finset.mul_sum, Finset.mul_sum,← Finset.sum_neg_distrib]
  field_simp
  congr
  funext k
  field_simp
  simp [𝓕.c_sq]
  field_simp
  conv_lhs =>
    enter [1, 2, 1, t]
    rw [magneticFieldMatrix_antisymm]
  rw [Time.deriv_eq, fderiv_fun_neg]
  simp [← Time.deriv_eq]
  · refine DifferentiableAt.fun_sum ?_
    intro k _
    apply DifferentiableAt.mul_const
    exact (hBd k).differentiableAt
  · change ContDiff ℝ ∞ (fun _ => 0)
    fun_prop
  · fun_prop

/-!

### C.2. The space derivative of the electric field in terms of magnetic field

-/

lemma space_deriv_electricField_eq_magneticFieldMatrix {d : ℕ}
    {𝓕 : FreeSpace} {A : ElectromagneticPotential d}
    {s : Direction d} (P : IsPlaneWave 𝓕 A s) (hA : ContDiff ℝ ∞ A)
    (h : IsExtrema 𝓕 A 0)
    (t : Time) (x : Space d) (i k : Fin d) :
    ∂[k] (A.electricField 𝓕.c t · i) x =
    ∂[k] (fun x => 𝓕.c * ∑ j, A.magneticFieldMatrix 𝓕.c t x (i, j) * s.unit j) x := by
  have hA2 : ContDiff ℝ 2 A := hA.of_le ENat.LEInfty.out
  rw [P.electricField_space_deriv_eq_time_deriv hA2 t x i k,
    P.time_deriv_electricField_eq_magneticFieldMatrix hA h t x i, Time.deriv_eq, fderiv_const_mul,
    fderiv_fun_sum]
  simp [Finset.mul_sum, - Finset.sum_neg_distrib]
  rw [Space.deriv_eq_fderiv_basis, fderiv_fun_sum]
  simp [- Finset.sum_neg_distrib]
  congr
  funext j
  rw [fderiv_mul_const, fderiv_const_mul, fderiv_mul_const]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [← Space.deriv_eq_fderiv_basis, P.magneticFieldMatrix_space_deriv_eq_time_deriv hA2 t x i j k]
  simp [← Time.deriv_eq]
  field_simp
  any_goals apply Differentiable.differentiableAt
  · exact toFieldStrength_eval_differentiable_space hA2 t
  · apply Differentiable.mul_const
    exact toFieldStrength_eval_differentiable_space hA2 t
  · exact toFieldStrength_eval_differentiable_time hA2 x
  · intro i _
    apply Differentiable.differentiableAt
    apply Differentiable.const_mul
    apply Differentiable.mul_const
    exact toFieldStrength_eval_differentiable_space hA2 t
  · intro i _
    apply Differentiable.differentiableAt
    apply Differentiable.mul_const
    exact toFieldStrength_eval_differentiable_time hA2 x
  · apply Differentiable.fun_sum
    intro i _
    apply Differentiable.mul_const
    exact toFieldStrength_eval_differentiable_time hA2 x

/-!

### C.3. Electric field equal propogator cross magnetic field up to constant

-/

lemma electricField_eq_propogator_cross_magneticFieldMatrix {d : ℕ}
    {𝓕 : FreeSpace} {A : ElectromagneticPotential d}
    {s : Direction d} (P : IsPlaneWave 𝓕 A s) (hA : ContDiff ℝ ∞ A)
    (h : IsExtrema 𝓕 A 0) (i : Fin d) :
    ∃ C, ∀ t x, A.electricField 𝓕.c t x i =
    𝓕.c * ∑ j, A.magneticFieldMatrix 𝓕.c t x (i, j) * s.unit j + C := by
  have hA2 : ContDiff ℝ 2 A := hA.of_le ENat.LEInfty.out
  apply Space.equal_up_to_const_of_deriv_eq
  · fun_prop
  · exact (Differentiable.fun_sum fun j _ =>
      (magneticFieldMatrix_differentiable A hA2 (i, j)).mul_const _).const_mul _
  · intro t x
    rw [P.time_deriv_electricField_eq_magneticFieldMatrix hA _ t x i]
    congr
  · intro t x i
    rw [P.space_deriv_electricField_eq_magneticFieldMatrix hA]
    congr

/-!

## D. Recovering the propagation direction from two events

Subtracting the fields at two events removes the unknown constant backgrounds.
The electric difference is transverse, so contracting the magnetic difference
with it recovers the propagation direction whenever the electric field changes.

-/

/-- A skew matrix sends a vector to a vector orthogonal to it. -/
private lemma skew_contraction_zero {d : ℕ} (b : Fin d × Fin d → ℝ) (u : Fin d → ℝ)
    (hb : ∀ i j, b (i, j) = -b (j, i)) :
    ∑ i, (∑ j, b (i, j) * u j) * u i = 0 := by
  simp only [Finset.sum_mul]
  apply eq_zero_of_neg_eq
  rw [← Finset.sum_neg_distrib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hb j i]
  ring

/-- Contraction of the two field differences cancels the transverse term. -/
private lemma direction_contraction {d : ℕ} (e u : Fin d → ℝ) (b : Fin d × Fin d → ℝ)
    (hb : ∀ i j, b (i, j) = u j * e i - u i * e j)
    (he : ∀ i, e i = ∑ j, b (i, j) * u j) (j : Fin d) :
    ∑ i, b (i, j) * e i = u j * ∑ i, e i ^ 2 := by
  have ht : ∑ i, e i * u i = 0 := by
    conv_lhs => arg 2; ext i; rw [he i]
    apply skew_contraction_zero
    intro i k
    rw [hb, hb]
    ring
  calc
    _ = u j * (∑ i, e i ^ 2) - e j * ∑ i, e i * u i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hb]
      ring
    _ = _ := by rw [ht, mul_zero, sub_zero]

/-- Two field samples with nonzero electric difference determine the direction
of a smooth vacuum plane wave. The events may be at the same spatial position. -/
lemma direction_of_field_differences {d : ℕ} {𝓕 : FreeSpace}
    {A : ElectromagneticPotential d} {s : Direction d}
    (P : IsPlaneWave 𝓕 A s) (hA : ContDiff ℝ ∞ A) (h : IsExtrema 𝓕 A 0)
    (t₀ t₁ : Time) (x₀ x₁ : Space d) (j : Fin d) :
    let e := fun i => A.electricField 𝓕.c t₁ x₁ i - A.electricField 𝓕.c t₀ x₀ i
    let b := fun ij => 𝓕.c.1 * (A.magneticFieldMatrix 𝓕.c t₁ x₁ ij -
      A.magneticFieldMatrix 𝓕.c t₀ x₀ ij)
    (∑ i, e i ^ 2) ≠ 0 → s.unit j = (∑ i, b (i, j) * e i) / ∑ i, e i ^ 2 := by
  intro e b hn
  apply (eq_div_iff hn).mpr
  symm
  apply direction_contraction e (fun k => s.unit k) b
  · intro i k
    have hA2 : ContDiff ℝ 2 A := hA.of_le ENat.LEInfty.out
    obtain ⟨C, hC⟩ := P.magneticFieldMatrix_eq_propogator_cross_electricField hA2 i k
    unfold b e
    rw [hC, hC]
    have hc : 𝓕.c.1 ≠ 0 := 𝓕.c.val_ne_zero
    field_simp
    ring
  · intro i
    obtain ⟨C, hC⟩ := P.electricField_eq_propogator_cross_magneticFieldMatrix hA h i
    unfold e b
    rw [hC, hC, add_sub_add_right_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

/-!

## E. Reconstruction without a known direction

All records use a single fixed position. When the directions disagree, equality
of the records forces both fields to be constant. The fields are still unique.
For analytic records, any time interval with nonempty interior suffices.

-/

section

variable {d : ℕ} {𝓕 : FreeSpace} {A D : ElectromagneticPotential d}
  {s r : Direction d}

/-- Agreement of the records for different directions forces a constant
electric record. This is the degenerate case of the two-event formula. -/
lemma electric_record_constant_of_ne
    (P : IsPlaneWave 𝓕 A s) (Q : IsPlaneWave 𝓕 D r)
    (hA : ContDiff ℝ ∞ A) (hD : ContDiff ℝ ∞ D)
    (ha : IsExtrema 𝓕 A 0) (hd : IsExtrema 𝓕 D 0) (x : Space d)
    (he : ∀ t, A.electricField 𝓕.c t x = D.electricField 𝓕.c t x)
    (hb : ∀ t, A.magneticFieldMatrix 𝓕.c t x = D.magneticFieldMatrix 𝓕.c t x)
    (hne : s ≠ r) (t : Time) :
    A.electricField 𝓕.c t x = A.electricField 𝓕.c 0 x := by
  let e := fun i => A.electricField 𝓕.c t x i - A.electricField 𝓕.c 0 x i
  by_cases hz : (∑ i, e i ^ 2) = 0
  · apply PiLp.ext
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (e j))).mp hz i
      (Finset.mem_univ i)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
  · exfalso
    apply hne
    have hu : s.unit = r.unit := by
      apply Space.eq_of_apply
      intro j
      have h₁ := P.direction_of_field_differences hA ha 0 t x x j hz
      have h₂ := Q.direction_of_field_differences hD hd 0 t x x j
      dsimp only at h₂
      rw [← he t, ← he 0, ← hb t, ← hb 0] at h₂
      exact h₁.trans (h₂ hz).symm
    cases s
    cases r
    simp only [Direction.mk.injEq]
    exact hu

/-- A constant electric record makes both plane wave fields constant. -/
lemma fields_constant_of_electric_record (P : IsPlaneWave 𝓕 A s)
    (hA : ContDiff ℝ 2 A) (x : Space d)
    (hc : ∀ t, A.electricField 𝓕.c t x = A.electricField 𝓕.c 0 x)
    (t : Time) (y : Space d) :
    A.electricField 𝓕.c t y = A.electricField 𝓕.c 0 x ∧
      A.magneticFieldMatrix 𝓕.c t y = A.magneticFieldMatrix 𝓕.c 0 x := by
  let u := ⟪y, s.unit⟫_ℝ - 𝓕.c.1 * t.val
  have he := hc ⟨(⟪x, s.unit⟫_ℝ - u) / 𝓕.c.1⟩
  rw [P.electricField_eq_electricFunction] at he
  have hphase : ⟪x, s.unit⟫_ℝ - 𝓕.c.1 * ((⟪x, s.unit⟫_ℝ - u) / 𝓕.c.1) = u := by
    rw [mul_div_cancel₀ _ 𝓕.c.val_ne_zero, sub_sub_cancel]
  change P.electricFunction (⟪x, s.unit⟫_ℝ - 𝓕.c.1 *
    ((⟪x, s.unit⟫_ℝ - u) / 𝓕.c.1)) = _ at he
  rw [hphase] at he
  have hE : A.electricField 𝓕.c t y = A.electricField 𝓕.c 0 x :=
    (P.electricField_eq_electricFunction t y).trans he
  refine ⟨hE, ?_⟩
  funext ij
  obtain ⟨i, j⟩ := ij
  obtain ⟨C, hC⟩ := P.magneticFieldMatrix_eq_propogator_cross_electricField hA i j
  rw [hC, hC, hE]

/-- A single stationary detector determines both fields of a smooth vacuum
plane wave, even when the direction is unknown and the record is constant. -/
lemma fields_eq_of_single_detector
    (P : IsPlaneWave 𝓕 A s) (Q : IsPlaneWave 𝓕 D r)
    (hA : ContDiff ℝ ∞ A) (hD : ContDiff ℝ ∞ D)
    (ha : IsExtrema 𝓕 A 0) (hd : IsExtrema 𝓕 D 0) (x : Space d)
    (he : ∀ t, A.electricField 𝓕.c t x = D.electricField 𝓕.c t x)
    (hb : ∀ t, A.magneticFieldMatrix 𝓕.c t x = D.magneticFieldMatrix 𝓕.c t x) :
    A.electricField 𝓕.c = D.electricField 𝓕.c ∧
      A.magneticFieldMatrix 𝓕.c = D.magneticFieldMatrix 𝓕.c := by
  have hA2 : ContDiff ℝ 2 A := hA.of_le ENat.LEInfty.out
  have hD2 : ContDiff ℝ 2 D := hD.of_le ENat.LEInfty.out
  by_cases hsr : s = r
  · subst r
    refine P.fields_eq_of_detector_eq Q hA2 hD2 x 0 ?_ ?_ 0 x (hb 0)
    · rw [inner_zero_left]
      exact (ne_of_gt 𝓕.c.pos).symm
    · intro t
      simpa using he t
  have ca := P.electric_record_constant_of_ne Q hA hD ha hd x he hb hsr
  have cb := Q.electric_record_constant_of_ne P hD hA hd ha x
    (fun t => (he t).symm) (fun t => (hb t).symm) (Ne.symm hsr)
  have a := P.fields_constant_of_electric_record hA2 x ca
  have b := Q.fields_constant_of_electric_record hD2 x cb
  constructor
  · funext t y
    exact (a t y).1.trans ((he 0).trans (b t y).1.symm)
  · funext t y
    exact (a t y).2.trans ((hb 0).trans (b t y).2.symm)

/-- For real analytic electric and magnetic records, agreement on an arbitrary
open interval of positive length suffices for global field equality. -/
lemma fields_eq_of_analytic_window
    (P : IsPlaneWave 𝓕 A s) (Q : IsPlaneWave 𝓕 D r)
    (hA : ContDiff ℝ ∞ A) (hD : ContDiff ℝ ∞ D)
    (ha : IsExtrema 𝓕 A 0) (hd : IsExtrema 𝓕 D 0) (x : Space d)
    (a b : ℝ) (hab : a < b)
    (h₁ : AnalyticOnNhd ℝ (fun t : ℝ => (A.electricField 𝓕.c ⟨t⟩ x,
      A.magneticFieldMatrix 𝓕.c ⟨t⟩ x)) Set.univ)
    (h₂ : AnalyticOnNhd ℝ (fun t : ℝ => (D.electricField 𝓕.c ⟨t⟩ x,
      D.magneticFieldMatrix 𝓕.c ⟨t⟩ x)) Set.univ)
    (hw : ∀ t ∈ Set.Ioo a b, (A.electricField 𝓕.c ⟨t⟩ x,
      A.magneticFieldMatrix 𝓕.c ⟨t⟩ x) = (D.electricField 𝓕.c ⟨t⟩ x,
      D.magneticFieldMatrix 𝓕.c ⟨t⟩ x)) :
    A.electricField 𝓕.c = D.electricField 𝓕.c ∧
      A.magneticFieldMatrix 𝓕.c = D.magneticFieldMatrix 𝓕.c := by
  obtain ⟨z, haz, hzb⟩ := exists_between hab
  have hrec := h₁.eq_of_eventuallyEq h₂ (z₀ := z)
    (Filter.eventually_of_mem (Ioo_mem_nhds haz hzb) hw)
  exact P.fields_eq_of_single_detector Q hA hD ha hd x
    (fun t => congrArg Prod.fst (congrFun hrec t.val))
    (fun t => congrArg Prod.snd (congrFun hrec t.val))

end

end IsPlaneWave

end ElectromagneticPotential

end Electromagnetism
