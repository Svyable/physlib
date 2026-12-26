/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SpinSpectator
public import QuantumInfo.Measurements.UnboundedFeedbackCapacity

/-!
# Holevo information after recombination

A single absorbing sector contributes a classical flag alongside the surviving quantum state.

## i. Overview

The eigenvalues of a live memory are subnormalized. Adjoining one scalar
eigenvalue for its missing trace gives the entropy of a block diagonal
state. We work directly with its spectrum, allowing arbitrary live blocks
and unnormalized message weights so impossible histories cost zero.

At each history the information in the flag must be charged separately
when the survival law depends on the message. Entropies are in nats.

## ii. Key results

- `split_chi` separates the loss flag from live spectral information.
- `chi_le` charges the logarithm of the live dimension only on surviving mass.
- `uniform_loss` eliminates the flag charge for message-independent loss.

## iii. Table of contents

- A. Subnormalized entropy
- B. The flagged ensemble

## iv. References

The memory and binary information conventions are those of
`QuantumInfo.Measurements.RetainedSpinMemory` and
`QuantumInfo.Measurements.FeedbackInformation`.
-/

@[expose] public section
noncomputable section

namespace GuessTrial.OpenSpin.Holevo

open Matrix Real BinaryChannel.Feedback
open scoped ComplexOrder

/-! ## A. Subnormalized entropy -/

variable {D M : Type*} [Fintype D] [DecidableEq D] [Fintype M]

/-- Spectral entropy of a positive operator, with its actual trace. -/
def entropy (X : Op D) (hX : PosSemidef X) : ℝ :=
  ∑ i, negMulLog (hX.1.eigenvalues i)

lemma eigen_sum {X : Op D} (hX : PosSemidef X) :
    ∑ i, hX.1.eigenvalues i = (trace X).re := by
  rw [hX.1.trace_eq_sum_eigenvalues, Complex.re_sum]
  rfl

lemma entropy_floor {X : Op D} (hX : PosSemidef X) :
    negMulLog (trace X).re ≤ entropy X hX := by
  rw [← eigen_sum hX, entropy]
  let v := hX.1.eigenvalues
  change negMulLog (∑ i, v i) ≤ ∑ i, negMulLog (v i)
  simp only [negMulLog_def]
  rw [← Finset.sum_neg_distrib, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hv : 0 ≤ v i := hX.eigenvalues_nonneg i
  rcases hv.eq_or_lt with h | h
  · simp [← h]
  exact mul_le_mul_of_nonpos_left (log_le_log h
    (Finset.single_le_sum (fun j _ ↦ hX.eigenvalues_nonneg j) hi)) (neg_nonpos.mpr hv)

omit [DecidableEq D] in
lemma flat_entropy [Nonempty D] (q : ℝ) :
    (∑ _ : D, negMulLog (q / Fintype.card D)) =
      negMulLog q + q * log (Fintype.card D) := by
  have hd : (Fintype.card D : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases h : q = 0
  · simp [h]
  simp only [negMulLog_def]
  rw [log_div h hd]
  field_simp
  ring

/-- Uniform eigenvalues maximize entropy at fixed surviving trace. -/
lemma entropy_ceiling [Nonempty D] {X : Op D} (hX : PosSemidef X) :
    entropy X hX ≤ negMulLog (trace X).re + (trace X).re * log (Fintype.card D) := by
  have hd : 0 < (Fintype.card D : ℝ) := by positivity
  have h := concaveOn_negMulLog.le_map_sum (t := Finset.univ)
    (w := fun _ : D ↦ (Fintype.card D : ℝ)⁻¹) (p := hX.1.eigenvalues)
    (fun _ _ ↦ inv_nonneg.mpr hd.le) (by simp [hd.ne'])
    (fun i _ ↦ hX.eigenvalues_nonneg i)
  simp only [smul_eq_mul, ← Finset.mul_sum, eigen_sum hX] at h
  rw [← flat_entropy (D := D), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    div_eq_inv_mul, entropy]
  exact (inv_mul_le_iff₀ hd).mp h

/-! ## B. The flagged ensemble -/

omit [DecidableEq D] in
/-- Probability that the conditional spin memory has survived. -/
def alive (x : Memory D) : Prob :=
  ⟨(trace x.live).re, (Complex.nonneg_iff.mp x.positive.trace_nonneg).1, x.bounded⟩

variable (x : M → Memory D) (w : M → ℝ)

/-- Aggregate live block with the incoming mass still attached. -/
def pool : Op D := ∑ i, w i • (x i).live

omit [DecidableEq D] in
lemma pool_positive (hw : ∀ i, 0 ≤ w i) : PosSemidef (pool x w) :=
  posSemidef_sum _ fun i _ ↦ (x i).positive.smul (hw i)

/-- Total surviving mass at one terminal history. -/
def liveMass : ℝ := ∑ i, w i * (alive (x i) : ℝ)

omit [DecidableEq D] in
lemma pool_trace : (trace (pool x w)).re = liveMass x w := by
  simp only [pool, trace_sum, Complex.re_sum, trace_smul, Complex.real_smul,
    Complex.re_ofReal_mul, liveMass, alive]

/-- Information carried by the binary distinction between live and absorbed. -/
def flag : ℝ := step w (fun i ↦ alive (x i))

/-- Spectral entropy on the orthogonal sum of the live block and a single
absorbing state, whose eigenvalue is the missing trace. -/
def flagged (X : Op D) (hX : PosSemidef X) (mass : ℝ) : ℝ :=
  entropy X hX + negMulLog (mass - (trace X).re)

open Classical in
/-- Holevo quantity multiplied by the incoming probability of the history.
Subtracting the mass entropy removes the scale of the unnormalized mixture. -/
def chi : ℝ :=
  if hw : ∀ i, 0 ≤ w i then
    flagged (pool x w) (pool_positive x w hw) (∑ i, w i) - negMulLog (∑ i, w i) -
      ∑ i, w i * flagged (x i).live (x i).positive 1
  else 0

/-- The information beyond the flag equals the entropy excess of the pooled
live block minus the average individual excess. -/
lemma split_chi (hw : ∀ i, 0 ≤ w i) :
    chi x w = flag x w + (entropy (pool x w) (pool_positive x w hw) -
      negMulLog (liveMass x w)) -
      ∑ i, w i * (entropy (x i).live (x i).positive - negMulLog (alive (x i))) := by
  have h := mass_split w (fun i ↦ alive (x i))
  rw [chi, dite_eq_left hw, flag, step, flagged, pool_trace]
  change liveMass x w + _ = _ at h
  rw [eq_sub_of_add_eq' h]
  simp only [flagged, binEntropy_eq_negMulLog_add_negMulLog_one_sub, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, hit, liveMass, alive]
  ring

/-- Loss-aware dimension bound for arbitrary, possibly noncommuting,
conditional memories. The flag may itself reveal the message. -/
lemma chi_le [Nonempty D] (hw : ∀ i, 0 ≤ w i) :
    chi x w ≤ flag x w + liveMass x w * log (Fintype.card D) := by
  rw [split_chi x w hw]
  have h := entropy_ceiling (pool_positive x w hw)
  rw [pool_trace] at h
  apply (sub_le_self _ (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hw i) (sub_nonneg.mpr (entropy_floor (x i).positive)))).trans
  exact add_le_add le_rfl (by linarith only [h])

omit [DecidableEq D] in
lemma live_le (hw : ∀ i, 0 ≤ w i) : liveMass x w ≤ ∑ i, w i :=
  Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (hw i) (alive (x i)).2.2

omit [DecidableEq D] in
lemma flag_le [Nonempty M] (hw : ∀ i, 0 ≤ w i) :
    flag x w ≤ (∑ i, w i) * log 2 := by
  obtain ⟨μ, h⟩ := posterior w hw
  unfold flag
  conv_lhs => rw [h]
  rw [step_scale, step_prior, BinaryChannel.finiteInfo]
  apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun i _ ↦ hw i)
  exact (sub_le_self _ (Finset.sum_nonneg fun i _ ↦ mul_nonneg (μ i).2.1
    (binEntropy_nonneg (alive (x i)).2.1 (alive (x i)).2.2))).trans binEntropy_le_log_two

/-- When survival is independent of the message conditional on this history,
the only correction is survival times the logarithm of the live dimension. -/
lemma uniform_loss [Nonempty D] (hw : ∀ i, 0 ≤ w i) (q : Prob)
    (hq : ∀ i, alive (x i) = q) :
    chi x w ≤ (∑ i, w i) * (q : ℝ) * log (Fintype.card D) := by
  have h := chi_le x w hw
  simpa only [flag, hq, constant_step, zero_add, liveMass, ← Finset.sum_mul] using h

end GuessTrial.OpenSpin.Holevo

end
