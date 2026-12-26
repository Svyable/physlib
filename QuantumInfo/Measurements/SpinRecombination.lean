/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import QuantumInfo.Measurements.PositiveSpinFlow

/-!
# Spin recombination and decoherence

The trace deficit of the surviving density gives the total reaction probability.

## i. Overview

An arbitrary Hermitian spin Hamiltonian drives coherent evolution. Each
internal jump contributes a recycling term and a corresponding loss term.
Product channels contribute loss only. This describes irreversible exit
with no return from products. The reaction observable accepts the full
anisotropic network Hamiltonian. A projector jump damps coherences while
preserving its diagonal block, even when the Hamiltonian couples blocks.

## ii. Key results

- `survival_deriv` identifies the instantaneous reaction flux.
- `budget` proves trace nonincrease and nonnegativity of survival.
- `reaction` packages network reaction probabilities.
- `phase_split`, `phase_cross` and `phase_diagonal` isolate the projector dissipator.

## iii. Table of contents

- A. Spin-selective loss
- B. Time evolution and probability budget
- C. Coherence loss

## iv. References

The finite-dimensional generator is defined in `QuantumInfo.Measurements.PositiveSpinFlow`.
For spin-selective loss see Haberkorn, "Density matrix description of spin-selective
radical pair reactions" (1976).
-/

@[expose] public section
noncomputable section

namespace GuessTrial.OpenSpin

open Matrix Filter
open scoped Matrix.Norms.Elementwise ComplexOrder Topology

/-! ## A. Spin-selective loss -/

variable {D J R : Type*} [Fintype D] [Fintype J] [Fintype R]

/-- Sum of channel rate operators, with rates absorbed into amplitudes. -/
def rate (L : J → Op D) : Op D := ∑ j, (L j)ᴴ * L j

/-- The surviving-state drift. Internal jump channels `L` have a recycling
term in the generator. Product channels `B` leave the spin space. -/
def drift (H : Op D) (L : J → Op D) (B : R → Op D) : Op D :=
  (-Complex.I) • H - (1 / 2 : ℝ) • (rate L + rate B)

lemma rate_adjoint (L : J → Op D) : (rate L)ᴴ = rate L := by
  simp only [rate, conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose]

lemma drift_add {H : Op D} (hH : Hᴴ = H) (L : J → Op D) (B : R → Op D) :
    drift H L B + (drift H L B)ᴴ = -(rate L + rate B) := by
  rw [drift, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, hH,
    star_neg, Complex.star_def, Complex.conj_I, neg_neg, star_trivial,
    conjTranspose_add, rate_adjoint, rate_adjoint, neg_smul]
  have h : (1 / 2 : ℝ) • (rate L + rate B) + (1 / 2 : ℝ) • (rate L + rate B) =
      rate L + rate B := by
    rw [← add_smul, show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, one_smul]
  conv_rhs => rw [← h]
  abel

lemma recycling_trace (L : J → Op D) (ρ : Op D) :
    trace (∑ j, sandwich (L j) ρ) = trace (rate L * ρ) := by
  rw [rate, Finset.sum_mul, trace_sum, trace_sum]
  exact Finset.sum_congr rfl fun j _ ↦ trace_mul_cycle (L j) ρ (L j)ᴴ

/-- All internal jumps cancel from the trace derivative, independently of
the coherences between distinct spin configurations. -/
lemma trace_generator {H : Op D} (hH : Hᴴ = H) (L : J → Op D) (B : R → Op D) (ρ : Op D) :
    trace (generator (drift H L B) L ρ) = -trace (rate B * ρ) := by
  let K := drift H L B
  change trace (K * ρ + ρ * Kᴴ + ∑ j, sandwich (L j) ρ) = _
  rw [trace_add, trace_add, trace_mul_comm ρ, ← trace_add, ← add_mul, recycling_trace,
    show K + Kᴴ = -(rate L + rate B) from drift_add hH L B, neg_mul, add_mul,
    trace_neg, trace_add]
  abel

/-- Instantaneous reaction flux out of the surviving sector. -/
def flux (B : R → Op D) (ρ : Op D) : ℝ := (trace (rate B * ρ)).re

lemma flux_nonneg (B : R → Op D) {ρ : Op D} (hρ : PosSemidef ρ) :
    0 ≤ flux B ρ := by
  rw [flux, ← recycling_trace]
  have h : PosSemidef (∑ j, sandwich (B j) ρ) :=
    posSemidef_sum _ fun j _ ↦ hρ.mul_mul_conjTranspose_same (B j)
  exact (Complex.nonneg_iff.mp h.trace_nonneg).1

/-! ## B. Time evolution and probability budget -/

/-- Real trace of the unrecombined density at elapsed time `t`. -/
def survival (H : Op D) (L : J → Op D) (B : R → Op D) (ρ : Op D) (t : ℝ) : ℝ :=
  (trace (flow (drift H L B) L t ρ)).re

lemma trace_deriv {f : ℝ → Op D} {f' : Op D} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun x ↦ (trace (f x)).re) (trace f').re t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hc : Continuous (fun M : Op D ↦ (trace M).re) := by
    unfold trace
    fun_prop
  have ht := (hc.tendsto _).comp h.tendsto_slope_zero
  simpa only [Function.comp_def, trace_smul, trace_sub, Complex.sub_re,
    Complex.real_smul, Complex.re_ofReal_mul, smul_eq_mul] using! ht

/-- The probability derivative is exactly minus the product flux. -/
lemma survival_deriv {H : Op D} (hH : Hᴴ = H) (L : J → Op D) (B : R → Op D)
    (ρ : Op D) (t : ℝ) :
    HasDerivAt (survival H L B ρ) (-flux B (flow (drift H L B) L t ρ)) t := by
  have h := trace_deriv (flow_deriv (drift H L B) L ρ t)
  rw [trace_generator hH, Complex.neg_re] at h
  exact h

variable [DecidableEq D]

lemma survival_antitone {H : Op D} (hH : Hᴴ = H) (L : J → Op D) (B : R → Op D)
    {ρ : Op D} (hρ : PosSemidef ρ) : AntitoneOn (survival H L B ρ) (Set.Ici 0) := by
  have hd := survival_deriv hH L B ρ
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
  intro x hx
  rw [(hd x).deriv]
  exact neg_nonpos.mpr (flux_nonneg B (flow_positive _ _ (interior_subset hx) _ hρ))

/-- Positive, trace-nonincreasing dynamics for every nonnegative time. -/
lemma budget {H : Op D} (hH : Hᴴ = H) (L : J → Op D) (B : R → Op D)
    {ρ : Op D} (hρ : PosSemidef ρ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ survival H L B ρ t ∧ survival H L B ρ t ≤ (trace ρ).re := by
  have hp := flow_positive (drift H L B) L ht ρ hρ
  refine ⟨(Complex.nonneg_iff.mp hp.trace_nonneg).1, ?_⟩
  have h := survival_antitone hH L B hρ
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simpa only [survival, flow_zero] using h

/-- Anisotropic network reaction probability for a normalized input. The
network, internal jump amplitudes and reaction channels may all be non-diagonal. -/
def reaction {σ E : Type*} [Fintype σ] [DecidableEq σ] [Fintype E]
    (z : σ → Fin 3 → ℝ) (edges : E → SpinNetwork.Bond σ)
    (L : J → Op (SpinNetwork.Config σ)) (B : R → Op (SpinNetwork.Config σ))
    (ρ : Op (SpinNetwork.Config σ)) (hρ : PosSemidef ρ) (hn : (trace ρ).re = 1)
    (t : ℝ) (ht : 0 ≤ t) : Prob :=
  ⟨1 - survival (SpinNetwork.hamiltonian z edges) L B ρ t, by
    have h := budget (SpinNetwork.hamiltonian_adjoint z edges) L B hρ ht
    exact ⟨sub_nonneg.mpr (h.2.trans_eq hn), sub_le_self _ h.1⟩⟩

/-! ## C. Coherence loss -/

omit [DecidableEq D] in
/-- The dissipator of a self-adjoint projection. -/
def phase (P ρ : Op D) : Op D := P * ρ * P - (1 / 2 : ℝ) • (P * ρ + ρ * P)

omit [DecidableEq D] in
/-- Adding a projector as a unit-rate internal channel contributes the
dephasing dissipator even in the presence of arbitrary reaction operators. -/
lemma phase_split (H P ρ : Op D) (B : R → Op D) (hp : Pᴴ = P) (hi : P * P = P) :
    generator (drift H (fun _ : Unit ↦ P) B) (fun _ : Unit ↦ P) ρ =
      generator (drift H (fun _ : Empty ↦ (0 : Op D)) B) (fun _ : Empty ↦ 0) ρ +
        phase P ρ := by
  simp only [generator, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    drift, rate, Fintype.sum_unique, Fintype.sum_empty, hp, hi, zero_add, add_zero,
    sandwich, phase, smul_add, conjTranspose_sub, conjTranspose_add, conjTranspose_smul,
    star_trivial, sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  abel

omit [DecidableEq D] in
/-- Dephasing damps the cross block at half the jump rate. -/
lemma phase_cross (P Q ρ : Op D) (hi : P * P = P) (ho : P * Q = 0) :
    P * phase P ρ * Q = -(1 / 2 : ℝ) • (P * ρ * Q) := by
  rw [phase, mul_sub, mul_smul_comm, mul_add, ← mul_assoc P (P * ρ) P, ← mul_assoc P P, hi,
    sub_mul, smul_mul_assoc, add_mul, mul_assoc (P * ρ) P Q, ho, mul_zero,
    ← mul_assoc P ρ P, mul_assoc (P * ρ) P Q, ho, mul_zero, add_zero, zero_sub, neg_smul]

omit [DecidableEq D] in
/-- The same channel leaves the diagonal block unchanged. -/
lemma phase_diagonal (P ρ : Op D) (hi : P * P = P) : P * phase P ρ * P = 0 := by
  rw [phase, mul_sub, mul_smul_comm, mul_add, ← mul_assoc P (P * ρ) P, ← mul_assoc P P, hi,
    sub_mul, smul_mul_assoc, add_mul, mul_assoc (P * ρ) P P, hi,
    ← mul_assoc P ρ P, mul_assoc (P * ρ) P P, hi, ← two_smul ℝ, smul_smul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, sub_self]

end GuessTrial.OpenSpin

end
