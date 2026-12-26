/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Physlib.Electromagnetism.ThreeDimension.MaxwellEquations
public import Physlib.Electromagnetism.Vacuum.IsPlaneWave

/-!
# Observation of vacuum plane waves

Single-point detection of electromagnetic fields in free space.

## i. Overview

We work directly with the two divergence and two curl equations in three
dimensions. A smooth transverse plane wave can vanish at a detector until
any prescribed time. For finite sums the magnetic record can also be tested
using electric differences and the magnetic value at one reference time.

## ii. Key results

- `delayed_vacuum_wave` constructs a delayed solution of all four equations.

## iii. Table of contents

- A. Polarized vacuum fields
- B. Delayed signals

## iv. References

* None.
-/

@[expose] public noncomputable section

namespace Electromagnetism.ThreeDimension

open Space Time ClassicalMechanics ContDiff InnerProductSpace

/-!
## A. Polarized vacuum fields
-/

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- The four vacuum Maxwell equations in field form. -/
def VacuumFields (F : FreeSpace) (E B : Time → Space → V) : Prop :=
  ∀ t x, (∇ ⬝ E t) x = 0 ∧ (∇ ⬝ B t) x = 0 ∧
    (∇ ⨯ B t) x = F.μ₀ • F.ε₀ • ∂ₜ (fun u => E u x) t ∧
    (∇ ⨯ E t) x = - ∂ₜ (fun u => B u x) t

private lemma profile_deriv {f : ℝ → ℝ} (hf : Differentiable ℝ f) (a : V) (z : ℝ) :
    fderiv ℝ (fun u => f u • a) z 1 = deriv f z • a := by
  rw [fderiv_eq_smul_deriv, one_smul]
  exact ((hf z).hasDerivAt.smul_const a).deriv

/-- Transversality and the two polarization relations suffice for Maxwell's
equations for every differentiable waveform. -/
lemma polarized_vacuum (F : FreeSpace) (s : Direction) (a b : V)
    (ha : ∑ i, s.unit i * a i = 0) (hb : ∑ i, s.unit i * b i = 0)
    (hB : ∀ i : Fin 3, s.unit (i+1) * b (i+2) - s.unit (i+2) * b (i+1) =
      -(F.μ₀ * F.ε₀ * F.c.1) * a i)
    (hE : ∀ i : Fin 3, s.unit (i+1) * a (i+2) - s.unit (i+2) * a (i+1) =
      F.c.1 * b i) {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    VacuumFields F (planeWave (fun z => f z • a) F.c s)
      (planeWave (fun z => f z • b) F.c s) := by
  intro t x
  have hd (v : V) : Differentiable ℝ (fun z => f z • v) := hf.smul_const v
  have hdiv (v : V) (hv : ∑ i, s.unit i * v i = 0) :
      (∇ ⬝ planeWave (fun z => f z • v) F.c s t) x = 0 := by
    unfold Space.div
    simp only [planeWave_apply_space_deriv (hd v), Pi.smul_apply, smul_eq_mul,
      planeWave_eq, profile_deriv hf, PiLp.smul_apply]
    simp_rw [mul_left_comm (s.unit _) (deriv f _)]
    rw [← Finset.mul_sum, hv, mul_zero]
  refine ⟨hdiv a ha, hdiv b hb, ?_, ?_⟩
  · apply PiLp.ext
    intro i
    rw [planeWave_time_deriv (hd a)]
    simp only [Space.curl, PiLp.toLp_apply, planeWave_apply_space_deriv (hd b),
      Pi.smul_apply, planeWave_eq, profile_deriv hf, PiLp.smul_apply, smul_eq_mul]
    linear_combination deriv f (⟪x, s.unit⟫_ℝ - F.c.1 * t.val) * hB i
  · apply PiLp.ext
    intro i
    rw [planeWave_time_deriv (hd b)]
    simp only [Space.curl, PiLp.toLp_apply, planeWave_apply_space_deriv (hd a),
      Pi.smul_apply, planeWave_eq, profile_deriv hf, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul]
    linear_combination deriv f (⟪x, s.unit⟫_ℝ - F.c.1 * t.val) * hE i

/-!
## B. Delayed signals
-/

/-- A smooth vacuum field pair invisible through time `T` at an arbitrary
detector position, with a nonzero magnetic signal one phase unit later. -/
lemma delayed_vacuum_wave (F : FreeSpace) (x : Space) (T : ℝ) :
    ∃ (s : Direction) (e b : ℝ → V), ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ b ∧
      VacuumFields F (planeWave e F.c s) (planeWave b F.c s) ∧
      (∀ t : Time, t.val ≤ T →
        planeWave e F.c s t x = 0 ∧ planeWave b F.c s t x = 0) ∧
      planeWave b F.c s ⟨T + 1 / F.c.1⟩ x ≠ 0 := by
  let s : Direction := ⟨Space.basis 0, Space.basis.orthonormal.1 0⟩
  let a : V := WithLp.toLp 2 ![0, F.c.1, 0]
  let b : V := WithLp.toLp 2 ![0, 0, (1 : ℝ)]
  let u := ⟪x, s.unit⟫_ℝ - F.c.1 * T
  let f := fun z => Real.smoothTransition (u - z)
  have hf : ContDiff ℝ ∞ f :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hc : F.μ₀ * F.ε₀ * F.c.1 * F.c.1 = 1 := by
    rw [mul_assoc (F.μ₀ * F.ε₀), ← sq, F.c_sq]
    field_simp
  refine ⟨s, fun z => f z • a, fun z => f z • b, hf.smul contDiff_const,
    hf.smul contDiff_const, ?_, ?_, ?_⟩
  · refine polarized_vacuum F s a b ?_ ?_ ?_ ?_ (hf.differentiable (by simp))
    · simp [s, a, Fin.sum_univ_succ, Space.basis_apply]
    · simp [s, b, Fin.sum_univ_succ, Space.basis_apply]
    · intro i
      fin_cases i <;> norm_num [s, a, b, Space.basis_apply, neg_mul, hc]
    · intro i
      fin_cases i <;> norm_num [s, a, b, Space.basis_apply]
  · intro t ht
    have h : u - (⟪x, s.unit⟫_ℝ - F.c.1 * t.val) ≤ 0 :=
      sub_nonpos.mpr (sub_le_sub_left (mul_le_mul_of_nonneg_left ht F.c.pos.le) _)
    have hz := Real.smoothTransition.zero_of_nonpos h
    change f (⟪x, s.unit⟫_ℝ - F.c.1 * t.val) • a = 0 ∧
      f (⟪x, s.unit⟫_ℝ - F.c.1 * t.val) • b = 0
    simp [f, hz]
  · have h : u - (⟪x, s.unit⟫_ℝ - F.c.1 * (T + 1 / F.c.1)) = 1 := by
      unfold u
      rw [mul_add, mul_div_cancel₀ _ F.c.val_ne_zero]
      ring
    change Real.smoothTransition (u - (⟪x, s.unit⟫_ℝ - F.c.1 * (T + 1 / F.c.1))) • b ≠ 0
    rw [h, Real.smoothTransition.one, one_smul]
    intro he
    have := congrArg (fun v : V => v 2) he
    norm_num [b] at this

end Electromagnetism.ThreeDimension
