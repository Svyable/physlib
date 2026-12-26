/-
Copyright (c) 2025 Zhi Kai Pong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhi Kai Pong
-/
module

public import Physlib.SpaceAndTime.Space.CrossProduct
public import Physlib.SpaceAndTime.Space.Derivatives.Laplacian
/-!

# Wave equation

## i. Overview

In this module we define the wave equation in `d`-dimensional Euclidean space,
and prove that plane waves are solutions to the wave equation.
By a plne wave we mean a function of the form `f(t, x) = f₀(⟪x, s⟫_ℝ - c * t)` where
`s` is a direction vector and `c` is the propagation speed.

## ii. Key results

- `WaveEquation`: The general form of the wave equation where `c` is the propagation speed.
- `planeWave`: A vector-valued plane wave travelling in the direction of `s` with
  propagation speed `c`.
- `planeWave_waveEquation`: The plane wave satisfies the wave equation.

## iii. Table of contents

- A. The wave equation
- B. Plane wave solutions
  - B.1. Definition of a plane wave
  - B.2. Differentiablity conditions
  - B.3. Time derivatives of plane waves
  - B.4. Space derivatives of plane waves
  - B.5. Laplacian of plane waves
  - B.6. Plane waves satisfy the wave equation
- C. Old lemmas used throughout files
- D. Determining the direction from stationary detectors

## iv. References

* None.
-/

@[expose] public section

namespace ClassicalMechanics

open Space
open Time
open InnerProductSpace

/-!

## A. The wave equation

-/

/-- The general form of the wave equation where `c` is the propagation speed. -/
def WaveEquation {d} (f : Time → Space d → EuclideanSpace ℝ (Fin d))
    (t : Time) (x : Space d) (c : ℝ) : Prop :=
    c^2 • Δᵥ (f t) x - ∂ₜ (fun t => (∂ₜ (fun t => f t x) t)) t = 0

/-!

## B. Plane wave solutions

-/

/-!

### B.1. Definition of a plane wave

-/

/-- A vector-valued plane wave travelling in the direction of `s` with propagation speed `c`. -/
noncomputable def planeWave (f₀ : ℝ → EuclideanSpace ℝ (Fin d))
    (c : ℝ) (s : Direction d) : Time → Space d → EuclideanSpace ℝ (Fin d) :=
    fun t x => f₀ (⟪x, s.unit⟫_ℝ - c * t)

lemma planeWave_eq {d f₀ c x} {s : Direction d} :
    planeWave f₀ c s t x = f₀ (⟪x, s.unit⟫_ℝ - c * t) :=
  rfl

/-!

### B.2. Differentiablity conditions

-/

@[fun_prop]
lemma planeWave_differentiable_time {d f₀ c x} {s : Direction d}
    (h' : Differentiable ℝ f₀) :
    Differentiable ℝ (fun t => planeWave f₀ c s t x) := by
  simp only [planeWave_eq]
  apply Differentiable.comp <;> fun_prop

@[fun_prop]
lemma planeWave_differentiable_space {d f₀ c t} {s : Direction d}
    (h' : Differentiable ℝ f₀) :
    Differentiable ℝ (fun x => planeWave f₀ c s t x) := by
  simp only [planeWave_eq]
  apply Differentiable.comp
  · fun_prop
  · apply Differentiable.sub
    · refine Differentiable.inner ℝ ?_ ?_
      · fun_prop
      · fun_prop
    · fun_prop

@[fun_prop]
lemma planeWave_differentiable {s : Direction d}
    {f₀ : ℝ → EuclideanSpace ℝ (Fin d)}
    (h' : Differentiable ℝ f₀) : Differentiable ℝ ↿(planeWave f₀ c s) := by
  unfold planeWave
  change Differentiable ℝ (f₀ ∘ fun ((t : Time), x) => (inner ℝ x s.unit - c * t))
  apply Differentiable.comp
  · fun_prop
  · apply Differentiable.sub
    · apply Differentiable.inner
      repeat fun_prop
    · fun_prop

/-!

### B.3. Time derivatives of plane waves

-/

lemma planeWave_time_deriv {d f₀ c x} {s : Direction d}
    (h' : Differentiable ℝ f₀) :
    ∂ₜ (planeWave f₀ c s · x) = -c • fun t => planeWave (fderiv ℝ f₀ · 1) c s t x := by
  ext t i
  rw [Time.deriv_eq]
  change fderiv ℝ (f₀ ∘ fun t : Time => (inner ℝ x s.unit - c * t)) t 1 i = _
  rw [fderiv_comp, fderiv_const_sub, fderiv_const_mul]
  simp only [ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_smulₛₗ,
    RingHom.id_apply, _root_.neg_apply,
    FunLike.coe_smul, Pi.smul_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
    neg_mul, neg_inj, mul_eq_mul_left_iff]
  left
  simp
  rfl
  repeat fun_prop

lemma planeWave_time_deriv_time_deriv {d f₀ c x} {s : Direction d}
    (h' : ContDiff ℝ 2 f₀) :
    ∂ₜ (∂ₜ (planeWave f₀ c s · x)) = c ^ 2 • fun t => planeWave (iteratedDeriv 2 f₀) c s t x := by
  conv_lhs =>
    enter [1, i]
    rw [planeWave_time_deriv (h'.differentiable (by simp))]
  ext t i
  rw [Time.deriv_eq, fderiv_const_smul (by fun_prop)]
  simp only [fderiv_eq_smul_deriv, one_smul, neg_smul,
    FunLike.coe_smul, Pi.smul_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  rw [← Time.deriv_eq, planeWave_time_deriv (by fun_prop)]
  simp only [fderiv_eq_smul_deriv, one_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, neg_mul,
    mul_neg, neg_neg]
  ring_nf
  suffices h : (fun x => _root_.deriv (fun y => _root_.deriv f₀ y) x) =
      iteratedDeriv 2 f₀ by rw [h]
  simpa only [iteratedDeriv_one] using
    (iteratedDeriv_succ (n := 1) (f := f₀)).symm

/-!

### B.4. Space derivatives of plane waves

-/

open InnerProductSpace

lemma planeWave_space_deriv {d f₀ c} {s : Direction d}
    (h' : Differentiable ℝ f₀) (i : Fin d) :
    ∂[i] (planeWave f₀ c s t) =
    s.unit i • fun x => planeWave (fderiv ℝ f₀ · 1) c s t x:= by
  ext x j
  rw [Space.deriv_eq]
  change fderiv ℝ
    (f₀ ∘ fun x : Space d => (inner ℝ x s.unit - c * t)) x (Space.basis i) j = _
  rw [fderiv_comp]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, fderiv_eq_smul_deriv,
    PiLp.smul_apply, smul_eq_mul, one_smul, Pi.smul_apply]
  rw [fderiv_sub_const]
  rw [fderiv_inner_apply]
  simp only [fderiv_fun_const, _root_.zero_apply, inner_zero_right,
    fderiv_fun_id, ContinuousLinearMap.coe_id', id_eq, basis_inner, zero_add, mul_eq_mul_left_iff]
  left
  simp [planeWave_eq]
  repeat fun_prop

lemma planeWave_apply_space_deriv {d f₀ c} {s : Direction d}
    (h' : Differentiable ℝ f₀) (i j : Fin d) :
    ∂[i] (fun x => planeWave f₀ c s t x j) =
    s.unit i • fun x => planeWave (fderiv ℝ f₀ · 1) c s t x j := by
  funext x
  rw [Space.deriv_eq_fderiv_basis]
  change fderiv ℝ (EuclideanSpace.proj j ∘ fun x => (planeWave f₀ c s t x)) x (basis i) = _
  rw [fderiv_comp]
  simp only [ContinuousLinearMap.fderiv, ContinuousLinearMap.coe_comp, Function.comp_apply,
    PiLp.proj_apply, fderiv_eq_smul_deriv, one_smul, Pi.smul_apply, smul_eq_mul]
  rw [← Space.deriv_eq_fderiv_basis, planeWave_space_deriv]
  rfl
  · fun_prop
  · fun_prop
  · fun_prop

lemma planeWave_space_deriv_space_deriv {d f₀ c} {s : Direction d}
    (h' : ContDiff ℝ 2 f₀) (i : Fin d) :
    ∂[i] (∂[i] (planeWave f₀ c s t)) =
    s.unit i ^ 2 • fun x => planeWave (iteratedDeriv 2 f₀ ·) c s t x := by
  conv_lhs =>
    enter [2, j]
    rw [planeWave_space_deriv (h'.differentiable (by simp)) i]
  funext x
  rw [Space.deriv_eq_fderiv_basis, fderiv_const_smul]
  simp only [fderiv_eq_smul_deriv, one_smul, FunLike.coe_smul, Pi.smul_apply]
  rw [← Space.deriv_eq_fderiv_basis, planeWave_space_deriv]
  simp only [fderiv_eq_smul_deriv, one_smul, Pi.smul_apply]
  rw [smul_smul]
  congr 1
  · exact Eq.symm (pow_two (s.unit i))
  · congr
    funext x
    rw [iteratedDeriv_succ]
    simp
  · fun_prop
  · fun_prop

lemma planeWave_apply_space_deriv_space_deriv {d f₀ c} {s : Direction d}
    (h' : ContDiff ℝ 2 f₀) (i j : Fin d) :
    ∂[i] (∂[i] (fun x => planeWave f₀ c s t x j)) =
    (s.unit i) ^ 2 • fun x => planeWave (iteratedDeriv 2 f₀ ·) c s t x j := by
  conv_lhs =>
    enter [2, j]
    rw [planeWave_apply_space_deriv (h'.differentiable (by simp)) i]
  funext x
  rw [Space.deriv_eq_fderiv_basis, fderiv_const_smul]
  · simp only [fderiv_eq_smul_deriv, one_smul, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    rw [← Space.deriv_eq_fderiv_basis, planeWave_apply_space_deriv]
    · simp only [fderiv_eq_smul_deriv, one_smul, Pi.smul_apply, smul_eq_mul]
      ring_nf
      suffices h : (fun x => _root_.deriv (fun y => _root_.deriv f₀ y) x) =
          iteratedDeriv 2 f₀ by rw [h]
      simpa only [iteratedDeriv_one] using
        (iteratedDeriv_succ (n := 1) (f := f₀)).symm
    fun_prop
  · fun_prop

/-!

### B.5. Laplacian of plane waves

-/

lemma planeWave_laplacian {d f₀ c} {s : Direction d} (h' : ContDiff ℝ 2 f₀) :
    Δᵥ (planeWave f₀ c s t) = fun x => planeWave (iteratedDeriv 2 f₀ ·) c s t x := by
  ext x j
  rw [laplacianVec]
  conv_lhs =>
    enter [1, 2, i]
    rw [laplacian_eq_sum_snd_deriv]
    enter [0, x, 2, i]
    rw [planeWave_apply_space_deriv_space_deriv h']
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_mul]
  simp

/-!

### B.6. Plane waves satisfy the wave equation

-/

/-- The plane wave satisfies the wave equation. -/
theorem planeWave_waveEquation (c : ℝ) (s : Direction d)
    (f₀ : ℝ → EuclideanSpace ℝ (Fin d)) (hf₀ : ContDiff ℝ 2 f₀) :
    ∀ t x, WaveEquation (planeWave f₀ c s) t x c := by
  intro t x
  rw [WaveEquation, planeWave_laplacian hf₀, planeWave_time_deriv_time_deriv hf₀]
  simp

/-!

## C. Old lemmas used throughout files

These lemmas will eventually be moved, renamed and/or replaced.

-/

lemma wave_differentiable {s : Direction d} {c : ℝ} {x : Space d} :
    DifferentiableAt ℝ (fun x => inner ℝ x s.unit - c * t) x := by
  apply DifferentiableAt.sub
  apply DifferentiableAt.inner
  repeat fun_prop

lemma wave_dx2 {u v : Fin d} {s : Direction d}
    {f₀' : ℝ → ℝ →L[ℝ] EuclideanSpace ℝ (Fin d)} {f₀'' : ℝ → ℝ →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (h'' : ∀ x, HasFDerivAt (fun x' => f₀' x' 1) (f₀'' x) x) :
    (fderiv ℝ (fun x' => (inner ℝ ((f₀' (inner ℝ x' s.unit - c * t)) (s.unit u))
    (EuclideanSpace.single v 1))) x) (Space.basis u)
    =
    inner ℝ ((s.unit u) ^ 2 • f₀'' (inner ℝ x s.unit - c * t) 1) (EuclideanSpace.single v 1) := by
  rw [fderiv_inner_apply]
  have hdi' : (fderiv ℝ (fun x' => (f₀' (inner ℝ x' s.unit - c * t))
      (s.unit u)) x) (Space.basis u)
      =
      (s.unit u) ^ 2 • (f₀'' (inner ℝ x s.unit - c * t) 1) := by
    change (fderiv ℝ ((fun x' => f₀' x' (s.unit u)) ∘
        fun x' => (inner ℝ x' s.unit - c * t)) x) (Space.basis u) = _
    rw [fderiv_comp, fderiv_fun_sub]
    simp only [fderiv_fun_const, sub_zero, ContinuousLinearMap.coe_comp,
      Function.comp_apply]
    rw [fderiv_inner_apply]
    simp only [fderiv_fun_id, ContinuousLinearMap.coe_id', id_eq]
    trans (fderiv ℝ (fun x' => (f₀' x') (s.unit u • 1)) (inner ℝ x s.unit - c * t)) (s.unit u • 1)
    simp only [fderiv_fun_const, _root_.zero_apply, inner_zero_right,
      basis_inner, zero_add, fderiv_eq_smul_deriv, smul_eq_mul, mul_one]
    conv_lhs =>
      enter [1, 2, x']
      rw [ContinuousLinearMap.map_smul]
    rw [ContinuousLinearMap.map_smul, fderiv_fun_const_smul, pow_two]
    rw [HasFDerivAt.fderiv (h'' (inner ℝ x s.unit - c * t))]
    change s.unit u • s.unit u • (f₀'' (inner ℝ x s.unit - c * t) 1) = _
    rw [← smul_assoc, smul_eq_mul]
    repeat fun_prop
    · conv_lhs =>
        enter [x]
        rw [← mul_one (s.unit u), ← smul_eq_mul, ContinuousLinearMap.map_smul]
      fun_prop
    · exact wave_differentiable
  rw [hdi']
  simp only [PiLp.inner_apply, fderiv_fun_const,
    _root_.zero_apply, inner_zero_right, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply, zero_add]
  change DifferentiableAt ℝ ((fun x' => f₀' x' (s.unit u)) ∘
      (fun x => (inner ℝ x s.unit - c * t))) x
  apply DifferentiableAt.comp
  · conv_lhs =>
      enter [x]
      rw [← mul_one (s.unit u), ← smul_eq_mul, ContinuousLinearMap.map_smul]
    fun_prop
  · exact wave_differentiable
  · fun_prop

/-- If `f₀` is a function of `(inner ℝ x s - c * t)`, the fderiv of its components
with respect to spatial coordinates is equal to the corresponding component of
the propagation direction `s` times time derivative. -/
lemma space_fderiv_of_inner_product_wave_eq_space_fderiv
    {t : Time} {f₀ : ℝ → EuclideanSpace ℝ (Fin d)}
    {s : Direction d} {u v : Fin d} (h' : Differentiable ℝ f₀) :
    c * ((fun x' => (fderiv ℝ (fun x => inner ℝ (f₀ (inner ℝ x s.unit - c * t))
    (EuclideanSpace.single v 1)) x') ((Space.basis u))) x)
    =
    - s.unit u * ∂ₜ (fun t => f₀ (inner ℝ x s.unit - c * t)) t v := by
  simp [EuclideanSpace.inner_single_right]
  trans c * (fderiv ℝ (fun x => planeWave f₀ c s t x v) x) (Space.basis u)
  · rfl
  rw [← Space.deriv_eq_fderiv_basis, planeWave_apply_space_deriv h' u v]
  change _ = -(s.unit u * ∂ₜ (planeWave f₀ c s · x) t v)
  rw [planeWave_time_deriv h']
  simp only [fderiv_eq_smul_deriv, one_smul, Pi.smul_apply, smul_eq_mul, PiLp.smul_apply, neg_mul,
    mul_neg, neg_neg]
  ring

lemma time_differentiable_of_eq_planewave {s : Direction d}
    {f₀ : ℝ → EuclideanSpace ℝ (Fin d)} {f : Time → Space d → EuclideanSpace ℝ (Fin d)}
    (h' : Differentiable ℝ f₀) (hf : f = planeWave f₀ c s) :
    Differentiable ℝ fun t => f t x := by
  rw [hf]
  unfold planeWave
  fun_prop

open Matrix

lemma crossProduct_time_differentiable_of_right_eq_planewave {s : Direction}
    {f₀ : ℝ → EuclideanSpace ℝ (Fin 3)} {f : Time → Space → EuclideanSpace ℝ (Fin 3)}
    (h' : Differentiable ℝ f₀) (hf : f = planeWave f₀ c s) :
    DifferentiableAt ℝ (fun t => Space.basis.repr s.unit ⨯ₑ₃ (f t x)) t := by
  rw [hf, crossProduct]
  unfold planeWave
  apply differentiable_euclid
  intro i
  fin_cases i <;>
  · simp only [Fin.reduceFinMk, Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd,
    WithLp.equiv_apply, LinearMap.mk₂_apply, WithLp.equiv_symm_apply, PiLp.toLp_apply, cons_val]
    fun_prop

lemma crossProduct_differentiable_of_right_eq_planewave {s : Direction}
    {f₀ : ℝ → EuclideanSpace ℝ (Fin 3)} (h' : Differentiable ℝ f₀) :
    DifferentiableAt ℝ (fun u => Space.basis.repr s.unit ⨯ₑ₃ (f₀ u)) u := by
  rw [crossProduct]
  apply Differentiable.differentiableAt
  apply Differentiable.comp
  · simp only [WithLp.equiv_symm_apply]
    rw [@differentiable_euclidean]
    intro i
    simp only
    fun_prop
  apply differentiable_pi''
  intro i
  fin_cases i <;>
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, WithLp.equiv_apply,
    Fin.reduceFinMk, LinearMap.mk₂_apply, cons_val]
    fun_prop

lemma wave_fderiv_inner_eq_inner_fderiv_proj {f₀ : ℝ → EuclideanSpace ℝ (Fin d)}
    {s : Direction d} {i : Fin d} (h' : Differentiable ℝ f₀) :
    ∀ x y, s.unit i * (fderiv ℝ (fun x => f₀ (inner ℝ x s.unit - c * t)) x) y i
    =
    inner ℝ y s.unit * (fderiv ℝ (fun x => f₀ (inner ℝ x s.unit - c * t) i) x)
    (Space.basis i) := by
  intro x y
  change _ =
      inner ℝ y s.unit * (fderiv ℝ ((EuclideanSpace.proj i) ∘
      fun x => f₀ (inner ℝ x s.unit - c * t)) x) (Space.basis i)
  rw [fderiv_comp]
  simp only [ContinuousLinearMap.fderiv, ContinuousLinearMap.coe_comp, Function.comp_apply,
    PiLp.proj_apply]
  change s.unit i * (fderiv ℝ (f₀ ∘ fun x => (inner ℝ x s.unit - c * t)) x) y i =
      inner ℝ y s.unit * (fderiv ℝ (f₀ ∘ fun x => (inner ℝ x s.unit - c * t)) x)
      (Space.basis i) i
  rw [fderiv_comp, fderiv_fun_sub]
  simp only [fderiv_fun_const, sub_zero, ContinuousLinearMap.coe_comp,
    Function.comp_apply, differentiableAt_fun_id, differentiableAt_const, fderiv_inner_apply,
    _root_.zero_apply, inner_zero_right, fderiv_fun_id, ContinuousLinearMap.coe_id',
    id_eq, zero_add]
  simp only [fderiv_eq_smul_deriv, PiLp.smul_apply, smul_eq_mul, basis_inner]
  rw [← mul_one (s.unit i), ← smul_eq_mul (s.unit i)]
  rw [← mul_one (inner ℝ y s.unit), ← smul_eq_mul (inner ℝ y s.unit)]
  simp only [smul_eq_mul, mul_comm, one_mul, ← mul_assoc]
  repeat fun_prop

/-!

## D. Determining the direction from stationary detectors

A reference detector at the origin determines the unknown profile for known nonzero
speed. Additional detectors at positions in `S` test the direction. All records
are exact vector values over all real times.

-/

/-- One stationary detector cannot distinguish directions. At the origin it
determines the profile independently of either direction. -/
lemma planeWave_origin_eq_iff {d} {f g : ℝ → EuclideanSpace ℝ (Fin d)}
    {c : ℝ} (hc : c ≠ 0) (s r : Direction d) :
    (∀ t, planeWave f c s t 0 = planeWave g c r t 0) ↔ f = g := by
  constructor
  · intro h
    funext u
    have e := h ⟨-u / c⟩
    simp only [planeWave, inner_zero_left, zero_sub] at e
    change f (-(c * (-u / c))) = g (-(c * (-u / c))) at e
    rwa [mul_div_cancel₀ _ hc, neg_neg] at e
  · rintro rfl t
    simp [planeWave]

/-- Two directions give identical records at a detector exactly when their
projected displacement difference is a period of the common profile. -/
lemma planeWave_record_eq_iff_periodic {d} (f : ℝ → EuclideanSpace ℝ (Fin d))
    {c : ℝ} (hc : c ≠ 0) (s r : Direction d) (x : Space d) :
    (∀ t, planeWave f c s t x = planeWave f c r t x) ↔
      Function.Periodic f ⟪x, s.unit - r.unit⟫_ℝ := by
  have key (t : Time) : planeWave f c s t x =
      f ((⟪x, r.unit⟫_ℝ - c * t.val) + ⟪x, s.unit - r.unit⟫_ℝ) := by
    unfold planeWave
    rw [inner_sub_right]
    congr 1
    ring
  constructor
  · intro h u
    let t : Time := ⟨(⟪x, r.unit⟫_ℝ - u) / c⟩
    have e := h t
    rw [key] at e
    unfold planeWave at e
    have ht : ⟪x, r.unit⟫_ℝ - c * t.val = u := by
      unfold t
      dsimp
      rw [mul_div_cancel₀ _ hc, sub_sub_cancel]
    change f ((_ - c * t.val) + _) = f (_ - c * t.val) at e
    rwa [ht] at e
  · intro h t
    rw [key]
    exact h _

/-- If the detector positions fail to span space, opposite directions normal to
all positions have identical records for every profile and speed. -/
lemma planeWave_opposite_of_span_ne_top {d} {S : Set (Space d)}
    (hS : Submodule.span ℝ S ≠ ⊤) :
    ∃ s r : Direction d, s.unit ≠ r.unit ∧
      ∀ (f : ℝ → EuclideanSpace ℝ (Fin d)) (c : ℝ) (x : Space d), x ∈ S →
        ∀ t, planeWave f c s t x = planeWave f c r t x := by
  have h := mt Submodule.orthogonal_eq_bot_iff.mp hS
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  let s : Direction d := ⟨‖w‖⁻¹ • w, norm_smul_inv_norm hw0⟩
  refine ⟨s, ⟨-s.unit, by rw [norm_neg, s.norm]⟩, ?_, ?_⟩
  · intro he
    have hz := congrArg (fun y : Space d => ⟪s.unit, y⟫_ℝ)
      (show s.unit = -s.unit from he)
    norm_num [inner_neg_right, real_inner_self_eq_norm_sq, s.norm] at hz
  · intro f c x hx t
    have hxw := (Submodule.mem_orthogonal _ _).mp hw x (Submodule.subset_span hx)
    simp [planeWave, s, inner_neg_right, real_inner_smul_right, hxw]

/-- Exact geometry criterion for a profile with no nonzero period accessible
to a detector. This includes aperiodic profiles and periodic profiles with
each detector closer to the origin than half the least positive period. -/
lemma planeWave_direction_iff_span {d} (f : ℝ → EuclideanSpace ℝ (Fin d))
    {c : ℝ} (hc : c ≠ 0) (S : Set (Space d))
    (hp : ∀ x ∈ S, ∀ a : ℝ, |a| ≤ 2 * ‖x‖ → Function.Periodic f a → a = 0) :
    (∀ s r : Direction d, (∀ x ∈ S, ∀ t, planeWave f c s t x = planeWave f c r t x) →
      s.unit = r.unit) ↔ Submodule.span ℝ S = ⊤ := by
  constructor
  · intro h
    by_contra hS
    obtain ⟨s, r, hne, he⟩ := planeWave_opposite_of_span_ne_top hS
    exact hne (h s r (he f c))
  · intro hS s r he
    have hz : ∀ x ∈ S, ⟪x, s.unit - r.unit⟫_ℝ = 0 := by
      intro x hx
      apply hp x hx _ _ ((planeWave_record_eq_iff_periodic f hc s r x).mp (he x hx))
      calc
        _ ≤ ‖x‖ * ‖s.unit - r.unit‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖x‖ * (‖s.unit‖ + ‖r.unit‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
        _ = _ := by rw [s.norm, r.norm]; ring
    have hall : ∀ x ∈ Submodule.span ℝ S, ⟪x, s.unit - r.unit⟫_ℝ = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy => exact hz y hy
      | zero => simp
      | add _ _ _ _ ha hb => rw [inner_add_left, ha, hb, zero_add]
      | smul _ _ _ ha => rw [real_inner_smul_left, ha, mul_zero]
    rw [hS] at hall
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hall _ (Submodule.mem_top)))

/-- Half a period along the direction is already enough for ambiguity. At that
position opposite directions give identical records exactly when `p` is a period. -/
lemma planeWave_half_period_iff {d} (f : ℝ → EuclideanSpace ℝ (Fin d))
    {c : ℝ} (hc : c ≠ 0) (s : Direction d) (p : ℝ) :
    let r : Direction d := ⟨-s.unit, by rw [norm_neg, s.norm]⟩
    (∀ t, planeWave f c s t ((p / 2) • s.unit) =
      planeWave f c r t ((p / 2) • s.unit)) ↔ Function.Periodic f p := by
  intro r
  rw [planeWave_record_eq_iff_periodic f hc]
  have h : ⟪(p / 2) • s.unit, s.unit - r.unit⟫_ℝ = p := by
    change ⟪(p / 2) • s.unit, s.unit - -s.unit⟫_ℝ = p
    rw [real_inner_smul_left, inner_sub_right, inner_neg_right,
      real_inner_self_eq_norm_sq, s.norm]
    ring
  rw [h]

/-- For a profile without nonzero periods, exactly `d` extra stationary detectors
are needed in dimension `d` to determine an unknown direction, given the reference
record at the origin. The standard basis realizes this minimum. -/
lemma planeWave_least_detector_count {d} (f : ℝ → EuclideanSpace ℝ (Fin d))
    {c : ℝ} (hc : c ≠ 0) (hp : ∀ a : ℝ, Function.Periodic f a → a = 0) :
    IsLeast {n : ℕ | ∃ X : Fin n → Space d, ∀ s r : Direction d,
      (∀ x ∈ Set.range X, ∀ t, planeWave f c s t x = planeWave f c r t x) →
        s.unit = r.unit} d := by
  have h (S : Set (Space d)) := planeWave_direction_iff_span f hc S
    (fun _ _ a _ => hp a)
  constructor
  · refine ⟨Space.basis, (h _).mpr ?_⟩
    exact (Space.basis (d := d)).toBasis.span_eq
  · rintro n ⟨X, hX⟩
    have hn := finrank_le_of_span_eq_top ((h _).mp hX)
    simpa only [Space.finrank_eq_dim, Fintype.card_fin] using hn

end ClassicalMechanics
