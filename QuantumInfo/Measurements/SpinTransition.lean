/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Instances.Matrix
public import QuantumInfo.Measurements.AnisotropicSpinNetwork

/-!
# Coherent spin transitions and pulse discrimination

A nonzero off-diagonal interaction produces a detectable short-time transition.

## i. Overview

Exponentiation of a static Hermitian Hamiltonian gives a unitary operator.
Prepare a basis configuration and test for a distinct configuration after
a pulse. The probability divided by elapsed time squared converges to the
squared modulus of the coupling. The detector may have false positives
and missed events. The comparison uses zero duration as a reference.

## ii. Key results

- `quadratic_limit` gives the exact short-time coefficient.
- `frozen_limit_iff` classifies the vanishing nuclear flip coefficients.
- `pulse_capacity` gives positive binary capacity under nonzero contrast.
- `exchange_limit` computes exchange in the presence of local fields.

## iii. Table of contents

- A. Unitary propagation
- B. Observable transitions
- C. Spin readout

## iv. References

The Hamiltonians are from `QuantumInfo.Measurements.AnisotropicSpinNetwork`.
The readout uses `QuantumInfo.Measurements.BinarySensorCapacity`.
-/

@[expose] public section
noncomputable section

namespace GuessTrial.SpinNetwork

open Matrix Complex Filter
open scoped Matrix.Norms.Operator Topology

/-! ## A. Unitary propagation -/

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Evolution in angular frequency units for a static spin Hamiltonian. -/
def pulse (H : Matrix D D ℂ) (t : ℝ) : Matrix D D ℂ :=
  NormedSpace.exp (t • ((-I) • H))

lemma pulse_zero (H : Matrix D D ℂ) : pulse H 0 = 1 := by
  simp [pulse]

lemma pulse_deriv (H : Matrix D D ℂ) (t : ℝ) :
    HasDerivAt (pulse H) (((-I) • H) * pulse H t) t :=
  hasDerivAt_exp_smul_const' ((-I) • H) t

lemma pulse_unitary {H : Matrix D D ℂ} (h : Hᴴ = H) (t : ℝ) :
    pulse H t ∈ unitary (Matrix D D ℂ) := by
  apply @NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (Matrix D D ℂ) _ _ _ _
    ⟨continuous_id.matrix_conjTranspose⟩
  change star (t • ((-I) • H)) = -(t • ((-I) • H))
  rw [star_eq_conjTranspose, conjTranspose_smul, conjTranspose_smul, h, star_trivial,
    star_neg, Complex.star_def, conj_I, neg_neg, neg_smul, smul_neg, neg_neg]

/-- Conservation of total probability for an initial basis state. -/
lemma normalized {H : Matrix D D ℂ} (h : Hᴴ = H) (t : ℝ) (v : D) :
    ∑ u, normSq (pulse H t u v) = 1 := by
  have hh := congrArg (fun M : Matrix D D ℂ ↦ M v v) (pulse_unitary h t).1
  simp only [star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply, one_apply_eq] at hh
  apply ofReal_injective
  rw [ofReal_sum, ofReal_one, ← hh]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.star_def, mul_comm, mul_conj]

/-- Born probability of detecting final configuration `u` after preparing `v`. -/
def transition (H : Matrix D D ℂ) (h : Hᴴ = H) (u v : D) (t : ℝ) : Prob :=
  ⟨normSq (pulse H t u v), normSq_nonneg _,
    (Finset.single_le_sum (f := fun i ↦ normSq (pulse H t i v))
      (fun _ _ ↦ normSq_nonneg _) (Finset.mem_univ u)).trans_eq (normalized h t v)⟩

/-! ## B. Observable transitions -/

lemma amplitude_deriv (H : Matrix D D ℂ) (u v : D) :
    HasDerivAt (fun t ↦ pulse H t u v) (-I * H u v) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hc : Continuous (fun M : Matrix D D ℂ ↦ M u v) := by fun_prop
  have ht := (hc.tendsto _).comp (pulse_deriv H 0).tendsto_slope_zero
  simp only [Function.comp_def, Matrix.smul_apply, Matrix.sub_apply, pulse_zero, mul_one] at ht
  simpa only [pulse_zero, smul_eq_mul] using ht

/-- Short-time probability has the exact quadratic coefficient given by
the squared modulus of the off-diagonal Hamiltonian element. -/
lemma quadratic_limit {H : Matrix D D ℂ} (h : Hᴴ = H) {u v : D} (huv : u ≠ v) :
    Tendsto (fun t : ℝ ↦ (transition H h u v t : ℝ) / t ^ 2)
      (𝓝[>] 0) (𝓝 (normSq (H u v))) := by
  have hd := (amplitude_deriv H u v).tendsto_slope_zero_right
  have hn := (Complex.continuous_normSq.tendsto _).comp hd
  simpa [Function.comp_def, pulse_zero, Matrix.one_apply, huv, Complex.real_smul,
    transition, div_eq_mul_inv, mul_comm, pow_two] using hn

lemma transition_zero {H : Matrix D D ℂ} (h : Hᴴ = H) {u v : D} (huv : u ≠ v) :
    (transition H h u v 0 : ℝ) = 0 := by
  simp [transition, pulse_zero, huv]

/-- Any nonzero off-diagonal coupling enables a detectable transition at
all sufficiently short positive times. -/
lemma transition_pos {H : Matrix D D ℂ} (h : Hᴴ = H) {u v : D} (huv : u ≠ v)
    (he : H u v ≠ 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (transition H h u v t : ℝ) := by
  filter_upwards [(quadratic_limit h huv).eventually (lt_mem_nhds (normSq_pos.mpr he))] with t ht
  exact lt_of_not_ge fun hn ↦ ht.not_ge (div_nonpos_of_nonpos_of_nonneg hn (sq_nonneg _))

/-! ## C. Spin readout -/

/-- A single hyperfine interaction has zero leading flip probability in
every nuclear up-to-down channel precisely in the frozen regime. -/
lemma frozen_limit_iff (A : Tensor) :
    (∀ u v : Fin 2, Tendsto (fun t : ℝ ↦
      (transition (block A) (block_adjoint A) (u, 1) (v, 0) t : ℝ) / t ^ 2)
        (𝓝[>] 0) (𝓝 0)) ↔ ∀ i, A i 0 = 0 ∧ A i 1 = 0 := by
  rw [← frozen_iff]
  have hl (u v : Fin 2) := quadratic_limit (block_adjoint A)
    (show (u, (1 : Fin 2)) ≠ (v, 0) by simp)
  constructor
  · exact fun h u v ↦ normSq_eq_zero.mp (tendsto_nhds_unique (hl u v) (h u v))
  · intro h u v
    simpa only [h u v, map_zero] using hl u v

/-- A calibrated two-outcome detector distinguishes short pulses from zero
duration when the transition is active and the readout has contrast. -/
lemma pulse_capacity {H : Matrix D D ℂ} (h : Hᴴ = H) {u v : D} (huv : u ≠ v)
    (he : H u v ≠ 0) (dark bright : Prob) (hc : dark ≠ bright) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < BinaryChannel.capacity
      (Receptor.mix (transition H h u v 0) dark bright)
      (Receptor.mix (transition H h u v t) dark bright) := by
  filter_upwards [transition_pos h huv he] with t ht
  apply BinaryChannel.capacity_pos
  intro heq
  have hr := congrArg (fun x : Prob ↦ (x : ℝ)) heq
  simp only [Receptor.mix, transition_zero h huv] at hr
  have hz : (transition H h u v t : ℝ) * ((dark : ℝ) - bright) = 0 := by linarith only [hr]
  exact hc (Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left ht.ne')))

/-- Exchange across a bond turns on quadratically with coefficient
`(Jxx + Jyy)^2 / 16 + (Jxy - Jyx)^2 / 16`, regardless of the local fields. -/
lemma exchange_limit {σ : Type*} [Fintype σ] [DecidableEq σ]
    (b : Bond σ) (z : σ → Fin 3 → ℝ) {u v : Config σ}
    (hu : u b.left = 0) (hv : v b.left = 1) (hu' : u b.right = 1) (hv' : v b.right = 0)
    (hs : ∀ k, k ≠ b.left → k ≠ b.right → u k = v k) :
    Tendsto (fun t : ℝ ↦ (transition _ (hamiltonian_adjoint z (fun _ : Unit ↦ b))
      u v t : ℝ) / t ^ 2) (𝓝[>] 0)
      (𝓝 (((b.tensor 0 0 + b.tensor 1 1) ^ 2 + (b.tensor 0 1 - b.tensor 1 0) ^ 2) / 16)) := by
  have huv : u ≠ v := by
    intro he
    rw [he, hv] at hu
    exact one_ne_zero hu
  have hl := quadratic_limit (hamiltonian_adjoint z (fun _ : Unit ↦ b)) huv
  rw [exchange b z hu hv hu' hv' hs] at hl
  convert hl using 2
  rw [Complex.normSq_apply]
  norm_num
  ring

end GuessTrial.SpinNetwork

end
