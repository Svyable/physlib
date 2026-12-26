/-
Copyright (c) 2025 Zhi Kai Pong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhi Kai Pong
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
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
  - B.7. Reconstruction from a moving detector
  - B.8. Finite observation windows
- C. Old lemmas used throughout files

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

### B.7. Reconstruction from a moving detector

The detector records the full vector at every real time. The speed and direction of
propagation and the detector trajectory are known. No regularity is needed for the
reconstruction formula. For twice continuously differentiable profiles the fields
are solutions by `planeWave_waveEquation`.

-/

/-- A uniformly moving detector samples the profile at an affine function of time. -/
lemma planeWave_detector_eq {d} (f : ℝ → EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (s : Direction d) (x v : Space d) (t : Time) :
    planeWave f c s t (x + t.val • v) =
      f (⟪x, s.unit⟫_ℝ + (⟪v, s.unit⟫_ℝ - c) * t.val) := by
  unfold planeWave
  rw [inner_add_left, real_inner_smul_left]
  congr 1
  ring

/-- The sample at the indicated time recovers the profile at phase `u`. -/
lemma planeWave_detector_recover {d} (f : ℝ → EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (s : Direction d) (x v : Space d) (h : ⟪v, s.unit⟫_ℝ ≠ c) (u : ℝ) :
    let τ := (u - ⟪x, s.unit⟫_ℝ) / (⟪v, s.unit⟫_ℝ - c)
    planeWave f c s ⟨τ⟩ (x + τ • v) = f u := by
  intro τ
  rw [planeWave_detector_eq]
  change f (_ + _ * τ) = f u
  unfold τ
  rw [mul_div_cancel₀ _ (sub_ne_zero.mpr h), add_sub_cancel]

/-- At matching longitudinal speed, a nonzero linear profile shifted to vanish at
the sampled phase gives the same record as the zero field. -/
lemma planeWave_detector_blind {d} (c : ℝ) (s : Direction d) (x v : Space d)
    (h : ⟪v, s.unit⟫_ℝ = c) (a : EuclideanSpace ℝ (Fin d)) (t : Time) :
    planeWave (fun u => (u - ⟪x, s.unit⟫_ℝ) • a) c s t (x + t.val • v) = 0 := by
  simp [planeWave_detector_eq, h]

/-- Given a nonzero amplitude, the entire time record determines the profile exactly
when the detector's longitudinal velocity differs from the propagation speed. -/
lemma planeWave_detector_injective_iff {d} (c : ℝ) (s : Direction d) (x v : Space d)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) :
    Function.Injective (fun f : ℝ → EuclideanSpace ℝ (Fin d) =>
      fun t : Time => planeWave f c s t (x + t.val • v)) ↔ ⟪v, s.unit⟫_ℝ ≠ c := by
  constructor
  · intro hinj h
    have he : (fun u : ℝ => (u - ⟪x, s.unit⟫_ℝ) • a) = fun _ => 0 :=
      hinj (funext fun t => planeWave_detector_blind c s x v h a t)
    apply ha
    simpa using congrFun he (1 + ⟪x, s.unit⟫_ℝ)
  · intro h f g he
    funext u
    rw [← planeWave_detector_recover f c s x v h u,
      ← planeWave_detector_recover g c s x v h u]
    exact congrFun he _

/-!

### B.8. Finite observation windows

A smooth vector wave can remain invisible at a fixed detector throughout
the entire past and become nonzero later. This concerns the wave equation
without additional electromagnetic constraints.

-/

open ContDiff

/-- No bounded observation window at one point suffices for global recovery of
arbitrary smooth plane waves. The signal can first appear after the window. -/
lemma planeWave_delayed_signal {d} (s : Direction d) {c : ℝ} (hc : 0 < c)
    (x : Space d) (T : ℝ) {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) :
    ∃ f : ℝ → EuclideanSpace ℝ (Fin d), ContDiff ℝ ∞ f ∧
      (∀ t y, WaveEquation (planeWave f c s) t y c) ∧
      (∀ t : Time, t.val ≤ T → planeWave f c s t x = 0) ∧
      planeWave f c s ⟨T + 1 / c⟩ x ≠ 0 := by
  let u := ⟪x, s.unit⟫_ℝ - c * T
  let f := fun z : ℝ => Real.smoothTransition (u - z) • a
  have hf : ContDiff ℝ ∞ f :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).smul contDiff_const
  refine ⟨f, hf, planeWave_waveEquation c s f (hf.of_le ENat.LEInfty.out), ?_, ?_⟩
  · intro t ht
    have h : u - (⟪x, s.unit⟫_ℝ - c * t.val) ≤ 0 :=
      sub_nonpos.mpr (sub_le_sub_left (mul_le_mul_of_nonneg_left ht hc.le) _)
    exact (congrArg (fun r : ℝ => r • a) (Real.smoothTransition.zero_of_nonpos h)).trans
      (zero_smul ℝ a)
  · have h : u - (⟪x, s.unit⟫_ℝ - c * (T + 1 / c)) = 1 := by
      unfold u
      rw [mul_add, mul_div_cancel₀ _ hc.ne']
      ring
    change Real.smoothTransition (u - (⟪x, s.unit⟫_ℝ - c * (T + 1 / c))) • a ≠ 0
    rwa [h, Real.smoothTransition.one, one_smul]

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

end ClassicalMechanics
