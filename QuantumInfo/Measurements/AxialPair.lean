/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.HolevoEquality

/-!
# An exactly solvable axial radical pair

Solve all matrix elements for a three-spin open system.

## i. Overview

Two electrons couple to one spin-half nucleus through unequal zz tensors.
An electron phase flip and a recombination channel both have unit rate in
the chosen time units. The full generator resolves the Hamiltonian phase,
loss and additional damping of cross-sector coherences. The polarized
energy checks the interaction normalization.

## ii. Key results

- `pair_generator` diagonalizes the generator on matrix entries.
- `pair_entry` computes the evolution for any input matrix.
- `pair_norm` separates the two coherence rates.
- `pair_survival` gives the surviving trace at every finite time.

## iii. Table of contents

- A. Two electrons coupled to one nucleus
- B. Recombination and phase noise
- C. Exact propagator

## iv. References

`QuantumInfo.Measurements.AnisotropicSpinNetwork` defines the interaction
tensors. `QuantumInfo.Measurements.SpinRecombination` defines the drift.
-/

@[expose] public section
noncomputable section

namespace GuessTrial.OpenSpin.Holevo

open Matrix SpinNetwork Kronecker
open scoped Matrix.Norms.Elementwise ComplexOrder

/-! ## A. Two electrons coupled to one nucleus -/

/-- One radical pair and one spin-half nucleus. -/
abbrev PairBasis := Config (Site Unit Unit)

lemma pair_card : Fintype.card PairBasis = 8 := by
  simp [PairBasis, Config, Site, Fintype.card_fun]

/-- An axial hyperfine tensor with only its zz component nonzero. -/
def axial (g : ℝ) : Tensor := Matrix.of fun i j ↦ if i = 2 ∧ j = 2 then g else 0

/-- The electrons couple to the same nucleus with unequal axial strengths. -/
def pairBond (e : Bool) : Bond (Site Unit Unit) :=
  hyperfine () e () (axial (if e then 8 else 4))

/-- Zero external field, with both hyperfine interactions retained. -/
def pairEnergy : Op PairBasis := hamiltonian (fun _ _ ↦ 0) pairBond

lemma pair_adjoint : pairEnergyᴴ = pairEnergy := hamiltonian_adjoint _ _

lemma axial_block (g : ℝ) : block (axial g) = (g : ℂ) • (spin 2 ⊗ₖ spin 2) := by
  simp [block, Fin.sum_univ_three, axial]

lemma axial_diagonal (e : Bool) : (link (pairBond e)).IsDiag := by
  have hz : (spin 2).IsDiag := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [spin]
  intro u v huv
  rw [link, Matrix.of_apply]
  split
  next h =>
    have hn : (u (pairBond e).left, u (pairBond e).right) ≠
        (v (pairBond e).left, v (pairBond e).right) := by
      intro he
      apply huv
      funext k
      by_cases hl : k = (pairBond e).left
      · rw [hl]
        exact congrArg Prod.fst he
      by_cases hr : k = (pairBond e).right
      · rw [hr]
        exact congrArg Prod.snd he
      exact h k hl hr
    change block (axial _) _ _ = _
    rw [axial_block, Matrix.smul_apply, (hz.kronecker hz) hn, smul_zero]
  · rfl

lemma pair_expand : pairEnergy = link (pairBond true) + link (pairBond false) := by
  simp [pairEnergy, hamiltonian, Fintype.sum_bool]

lemma pair_diagonal : pairEnergy.IsDiag := by
  rw [pair_expand]
  exact (axial_diagonal true).add (axial_diagonal false)

lemma pair_polarized : pairEnergy (fun _ ↦ 0) (fun _ ↦ 0) = 3 := by
  rw [pair_expand]
  norm_num [link, pairBond, hyperfine, axial_block, spin]

/-! ## B. Recombination and phase noise -/

/-- Phase of the first electron under a Pauli Z jump. -/
def signZ (u : PairBasis) : ℂ := if u (.inl ((), false)) = 0 then 1 else -1

/-- Unit-rate phase flips. -/
def pairJump (_ : Unit) : Op PairBasis := diagonal signZ

/-- Unit-rate loss into a common unobserved product sector. -/
def pairProduct (_ : Unit) : Op PairBasis := 1

lemma jump_adjoint (i : Unit) : (pairJump i)ᴴ = pairJump i := by
  rw [pairJump, diagonal_conjTranspose]
  congr 1
  funext u
  simp [signZ, apply_ite star]

lemma jump_rate : rate pairJump = 1 := by
  simp only [rate, jump_adjoint, Fintype.sum_unique]
  rw [pairJump, diagonal_mul_diagonal]
  have h : (fun i ↦ signZ i * signZ i) = fun _ : PairBasis ↦ (1 : ℂ) := by
    funext i
    unfold signZ
    split <;> simp
  rw [h, diagonal_one]

lemma pair_drift : drift pairEnergy pairJump pairProduct = (-Complex.I) • pairEnergy - 1 := by
  have h : rate pairProduct = 1 := by simp [rate, pairProduct]
  rw [drift, jump_rate, h, smul_add, ← add_smul]
  norm_num

/-- Generator eigenvalue on an entry in the joint spin basis. -/
def exponentAt (u v : PairBasis) : ℂ :=
  -Complex.I * (pairEnergy u u - pairEnergy v v) - 2 + signZ u * signZ v

lemma pair_generator (ρ : Op PairBasis) (u v : PairBasis) :
    generator (drift pairEnergy pairJump pairProduct) pairJump ρ u v =
      exponentAt u v * ρ u v := by
  have h₁ : (pairEnergy * ρ) u v = pairEnergy u u * ρ u v := by
    conv_lhs => rw [← pair_diagonal.diagonal_diag, diagonal_mul]
    rfl
  have h₂ : (ρ * pairEnergy) u v = ρ u v * pairEnergy v v := by
    conv_lhs => rw [← pair_diagonal.diagonal_diag, mul_diagonal]
    rfl
  rw [pair_drift]
  simp only [generator, sandwich, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, conjTranspose_sub, conjTranspose_smul, pair_adjoint, conjTranspose_one,
    star_neg, Complex.star_def, Complex.conj_I, neg_neg, Fintype.sum_unique, jump_adjoint]
  simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, h₁, h₂, pairJump, mul_diagonal, diagonal_mul,
    smul_eq_mul, exponentAt]
  ring

/-! ## C. Exact propagator -/

/-- The actual matrix exponential for this pair. -/
def pairFlow (ρ : Op PairBasis) (t : ℝ) : Op PairBasis :=
  flow (drift pairEnergy pairJump pairProduct) pairJump t ρ

lemma scalar_trajectory (f : ℝ → ℂ) (z : ℂ)
    (hd : ∀ t, HasDerivAt f (z * f t) t) (t : ℝ) :
    f t = Complex.exp ((t : ℂ) * z) * f 0 := by
  have hz (s : ℝ) : HasDerivAt (fun x : ℝ ↦ Complex.exp (-(x : ℂ) * z) * f x) 0 s := by
    have h := ((((hasDerivAt_id' s).ofReal_comp.neg).mul_const z).cexp).mul (hd s)
    convert h using 1
    simp only [Complex.ofReal_one]
    ring
  have h := is_const_of_deriv_eq_zero (fun s ↦ (hz s).differentiableAt)
    (fun s ↦ (hz s).deriv) t 0
  rw [neg_mul, Complex.exp_neg, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero,
    one_mul] at h
  rw [← h, mul_inv_cancel_left₀ (Complex.exp_ne_zero _)]

/-- Exact phases, coherence decay and loss for arbitrary input matrices. -/
lemma pair_entry (ρ : Op PairBasis) (t : ℝ) (u v : PairBasis) :
    pairFlow ρ t u v = Complex.exp ((t : ℂ) * exponentAt u v) * ρ u v := by
  have hd (s : ℝ) : HasDerivAt (fun r ↦ pairFlow ρ r u v)
      (exponentAt u v * pairFlow ρ s u v) s := by
    rw [← pair_generator, hasDerivAt_iff_tendsto_slope_zero]
    have hc : Continuous (fun X : Op PairBasis ↦ X u v) := by fun_prop
    have h := (hc.tendsto _).comp
      (flow_deriv (drift pairEnergy pairJump pairProduct) pairJump ρ s).tendsto_slope_zero
    simpa only [Function.comp_def, Matrix.smul_apply, Matrix.sub_apply, pairFlow] using! h
  have h := scalar_trajectory _ _ hd t
  simpa only [pairFlow, flow_zero] using h

lemma pair_norm (ρ : Op PairBasis) (t : ℝ) (u v : PairBasis) :
    ‖pairFlow ρ t u v‖ =
      Real.exp (if signZ u = signZ v then -t else -3 * t) * ‖ρ u v‖ := by
  have hr (i : PairBasis) : (pairEnergy i i).im = 0 := by
    have h := congrArg Complex.im (congrArg (fun X : Op PairBasis ↦ X i i) pair_adjoint)
    simp [conjTranspose_apply] at h
    linarith
  rw [pair_entry, norm_mul, Complex.norm_exp, Complex.re_ofReal_mul]
  congr 2
  unfold exponentAt signZ
  by_cases hu : u (.inl ((), false)) = 0 <;> by_cases hv : v (.inl ((), false)) = 0 <;>
    norm_num [hu, hv, hr, Complex.mul_re] <;> ring

lemma pair_population (ρ : Op PairBasis) (t : ℝ) (i : PairBasis) :
    pairFlow ρ t i i = (Real.exp (-t) : ℂ) * ρ i i := by
  rw [pair_entry]
  have he : exponentAt i i = -1 := by
    unfold exponentAt signZ
    split <;> ring
  rw [he, mul_neg_one, Complex.ofReal_exp, Complex.ofReal_neg]

lemma pair_survival (ρ : Op PairBasis) (t : ℝ) :
    (trace (pairFlow ρ t)).re = Real.exp (-t) * (trace ρ).re := by
  simp only [trace, diag_apply, pair_population, ← Finset.mul_sum, Complex.re_ofReal_mul]

end GuessTrial.OpenSpin.Holevo

end
