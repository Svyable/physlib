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
- `invisible_iff_directional_sum` tests the magnetic and electric records.
- `invisible_iff_mode_sums` tests independent temporal modes.
- `invisible_four` gives an explicit nonzero example.

## iii. Table of contents

- A. Polarized vacuum fields
- B. Delayed signals
- C. Cancellation at a stationary detector
- D. Independent temporal modes
- E. A nonzero invisible superposition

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
    simp only [planeWave_apply_space_deriv (hd v)]
    simp only [Pi.smul_apply, smul_eq_mul,
      planeWave_eq, profile_deriv hf, PiLp.smul_apply]
    trans deriv f (⟪x, s.unit⟫_ℝ - F.c.1 * t.val) * ∑ i, s.unit i * v i
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    · rw [hv, mul_zero]
  refine ⟨hdiv a ha, hdiv b hb, ?_, ?_⟩
  · apply PiLp.ext
    intro i
    rw [planeWave_time_deriv (hd a)]
    simp only [Space.curl, PiLp.toLp_apply, planeWave_apply_space_deriv (hd b)]
    simp only [Pi.smul_apply, planeWave_eq, profile_deriv hf, PiLp.smul_apply, smul_eq_mul]
    linear_combination deriv f (⟪x, s.unit⟫_ℝ - F.c.1 * t.val) * hB i
  · apply PiLp.ext
    intro i
    rw [planeWave_time_deriv (hd b)]
    simp only [Space.curl, PiLp.toLp_apply, planeWave_apply_space_deriv (hd a)]
    simp only [Pi.smul_apply, planeWave_eq, profile_deriv hf, PiLp.smul_apply, PiLp.neg_apply,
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
    · simp [s, a, Space.basis_apply]
    · simp [s, b, Space.basis_apply]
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

/-!
## C. Cancellation at a stationary detector

The magnetic field of each plane wave contains an unknown constant matrix.
Subtracting a reference event allows one to test cancellation with just
the electric histories, propagation directions and one total magnetic sample.
-/

open ElectromagneticPotential

section

variable {ι : Type} [Fintype ι] {d : ℕ} {F : FreeSpace}
  {A : ι → ElectromagneticPotential d} {s : ι → Direction d}

/-- The contribution to the magnetic matrix determined by a direction and
electric vector, without the constant background. -/
def magneticContribution (F : FreeSpace) (s : Direction d)
    (e : EuclideanSpace ℝ (Fin d)) (ij : Fin d × Fin d) : ℝ :=
  1 / F.c.1 * (s.unit ij.2 * e ij.1 - s.unit ij.1 * e ij.2)

/-- Total magnetic change equals the change in the summed directional
contributions. No choice of the individual background matrices is needed. -/
lemma magnetic_change_sum (P : ∀ k, IsPlaneWave F (A k) (s k))
    (hA : ∀ k, ContDiff ℝ 2 (A k)) (x : Space d) (t u : Time) (ij : Fin d × Fin d) :
    (∑ k, (A k).magneticFieldMatrix F.c t x ij) -
      (∑ k, (A k).magneticFieldMatrix F.c u x ij) =
    (∑ k, magneticContribution F (s k) ((A k).electricField F.c t x) ij) -
      (∑ k, magneticContribution F (s k) ((A k).electricField F.c u x) ij) := by
  obtain ⟨i, j⟩ := ij
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨C, hC⟩ := (P k).magneticFieldMatrix_eq_propogator_cross_electricField (hA k) i j
  rw [hC, hC, add_sub_add_right_eq_sub]
  rfl

/-- A finite superposition is invisible exactly when the electric contributions
cancel, the total magnetic field vanishes once, and the directional contributions
have constant sum. This applies in particular to smooth vacuum plane waves. -/
lemma invisible_iff_directional_sum (P : ∀ k, IsPlaneWave F (A k) (s k))
    (hA : ∀ k, ContDiff ℝ 2 (A k)) (x : Space d) (u : Time) :
    (∀ t, (∑ k, (A k).electricField F.c t x) = 0 ∧
      ∀ ij, (∑ k, (A k).magneticFieldMatrix F.c t x ij) = 0) ↔
    (∀ t, (∑ k, (A k).electricField F.c t x) = 0) ∧
    (∀ ij, (∑ k, (A k).magneticFieldMatrix F.c u x ij) = 0) ∧
    ∀ t ij, (∑ k, magneticContribution F (s k) ((A k).electricField F.c t x) ij) =
      ∑ k, magneticContribution F (s k) ((A k).electricField F.c u x) ij := by
  constructor
  · intro h
    refine ⟨fun t => (h t).1, (h u).2, fun t ij => sub_eq_zero.mp ?_⟩
    rw [← magnetic_change_sum P hA x t u ij, (h t).2, (h u).2, sub_zero]
  · rintro ⟨he, hb, hw⟩ t
    refine ⟨he t, fun ij => ?_⟩
    have h := magnetic_change_sum P hA x t u ij
    rwa [hb, sub_zero, hw, sub_self] at h

end

/-!
## D. Independent temporal modes
-/

/-- For any collection of detector channels, expand each wave's trace in
a common linearly independent family of time signals. Invisibility is
equivalent to cancellation of the coefficients separately in every mode
and channel. Channels may include all electric and magnetic components. -/
lemma invisible_iff_mode_sums {ι κ J : Type} [Fintype ι] [Fintype κ]
    (trace : ι → Time → J → ℝ) (mode : κ → Time → ℝ) (a : ι → κ → J → ℝ)
    (hi : LinearIndependent ℝ mode)
    (hexp : ∀ i t j, trace i t j = ∑ k, a i k j * mode k t) :
    (∀ t j, (∑ i, trace i t j) = 0) ↔ ∀ k j, (∑ i, a i k j) = 0 := by
  have hsum (t : Time) (j : J) :
      (∑ i, trace i t j) = ∑ k, (∑ i, a i k j) * mode k t := by
    simp_rw [hexp, Finset.sum_mul]
    rw [Finset.sum_comm]
  constructor
  · intro h k j
    refine Fintype.linearIndependent_iff.mp hi (fun l => ∑ i, a i l j) ?_ k
    funext t
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      hsum] using h t j
  · intro h t j
    simp [hsum, h]

/-!
## E. A nonzero invisible superposition
-/

private def axisDirection (i : Fin 3) : Direction :=
  ⟨Space.basis i, Space.basis.orthonormal.1 i⟩

private def reverseDirection (s : Direction) : Direction :=
  ⟨-s.unit, by rw [norm_neg, s.norm]⟩

set_option maxHeartbeats 1600000 in
/-- Four quadratic plane waves in two opposite pairs give zero electric and
magnetic records for all time at the origin, yet have nonzero total electric
field one unit along the first axis. -/
lemma invisible_four (F : FreeSpace) :
    ∃ E B : Fin 4 → Time → Space → V, (∀ k, VacuumFields F (E k) (B k)) ∧
      (∀ t, (∑ k, E k t 0) = 0 ∧ (∑ k, B k t 0) = 0) ∧
      (∑ k, E k 0 (Space.basis 0) 2) ≠ 0 := by
  let s : Fin 4 → Direction := ![axisDirection 0, reverseDirection (axisDirection 0),
    axisDirection 1, reverseDirection (axisDirection 1)]
  let z : V := WithLp.toLp 2 ![0, 0, F.c.1]
  let x : V := WithLp.toLp 2 ![(1 : ℝ), 0, 0]
  let y : V := WithLp.toLp 2 ![0, (1 : ℝ), 0]
  let a : Fin 4 → V := ![z, z, -z, -z]
  let b : Fin 4 → V := ![-y, y, -x, x]
  let wave := fun (v : Fin 4 → V) (k : Fin 4) =>
    planeWave (fun u => u ^ 2 • v k) F.c (s k)
  have hc : F.μ₀ * F.ε₀ * F.c.1 * F.c.1 = 1 := by
    rw [mul_assoc (F.μ₀ * F.ε₀), ← sq, F.c_sq]
    field_simp
  refine ⟨wave a, wave b, ?_, ?_, ?_⟩
  · intro k
    refine polarized_vacuum F (s k) (a k) (b k) ?_ ?_ ?_ ?_
      (f := fun u => u ^ 2) (by fun_prop)
    · fin_cases k <;> norm_num [s, a, z, axisDirection, reverseDirection,
        Fin.sum_univ_succ, Space.basis_apply]
    · fin_cases k <;> norm_num [s, b, x, y, axisDirection, reverseDirection,
        Fin.sum_univ_succ, Space.basis_apply]
    · intro i
      fin_cases k <;> fin_cases i <;> norm_num [s, a, b, x, y, z, axisDirection,
        reverseDirection, Space.basis_apply, neg_mul, mul_neg, hc]
    · intro i
      fin_cases k <;> fin_cases i <;> norm_num [s, a, b, x, y, z, axisDirection,
        reverseDirection, Space.basis_apply]
  · intro t
    simp [wave, planeWave, a, b, Fin.sum_univ_succ, smul_neg]
  · norm_num [wave, planeWave, s, a, z, axisDirection, reverseDirection,
      inner_neg_right, Fin.sum_univ_succ, Space.basis_apply]

end Electromagnetism.ThreeDimension
