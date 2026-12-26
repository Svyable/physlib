/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.UnboundedFeedback

/-!
# Conditional quantum memory in a spin sensor

The state after a noisy measurement supplies the input to the next open evolution.

## i. Overview

For each message, the common history determines a conditional matrix.
A binary measurement on the surviving sector is followed by classical noise.
The lost sector behaves like a negative raw outcome. Its posterior mass
is one minus the trace of the live matrix.

Each interval allows a new Hermitian Hamiltonian, jump amplitudes, product
channels and duration. The bound concerns the classical reports alone.
It assumes no access to the final spin state or the environment.

## ii. Key results

- `recover` verifies the matrix conditioning rule at every history.
- `forget_report` recovers the nonselective measurement.
- `retained_le` bounds information by expected length times capacity.
- `distinguish_phase` gives an obstruction to tracking populations alone.

## iii. Table of contents

- A. Measurement of the surviving sector
- B. Conditioning on a noisy report
- C. Adaptive quantum memory
- D. A phase-sensitive memory

## iv. References

This combines `QuantumInfo.Measurements.SpinRecombination` and
`QuantumInfo.Measurements.UnboundedFeedback`.
-/

@[expose] public section
noncomputable section

namespace GuessTrial.OpenSpin

open Matrix BinaryChannel BinaryChannel.Feedback
open scoped Matrix.Norms.Elementwise ComplexOrder

/-! ## A. Measurement of the surviving sector -/

/-- Conditional density of the live spins. Missing trace is the probability
of already being in the absorbing product sector. -/
structure Memory (D : Type*) [Fintype D] where
  live : Op D
  positive : PosSemidef live
  bounded : (trace live).re ≤ 1

/-- A binary measurement of the live spins. -/
structure Probe (D : Type*) [Fintype D] [DecidableEq D] where
  yes : Op D
  no : Op D
  complete : yesᴴ * yes + noᴴ * no = 1

variable {D M : Type*} [Fintype D] [DecidableEq D]

/-- Propagate the conditional live density without replacing lost mass. -/
def advance {J R : Type*} [Fintype J] [Fintype R] {H : Op D} (hH : Hᴴ = H)
    (L : J → Op D) (B : R → Op D) {t : ℝ} (ht : 0 ≤ t) (x : Memory D) : Memory D :=
  ⟨flow (drift H L B) L t x.live, flow_positive _ _ ht _ x.positive,
    (budget hH L B x.positive ht).2.trans x.bounded⟩

variable (A : Probe D) (x : Memory D)

lemma split_live :
    (trace (sandwich A.yes x.live)).re + (trace (sandwich A.no x.live)).re =
      (trace x.live).re := by
  change (trace (A.yes * x.live * A.yesᴴ)).re + (trace (A.no * x.live * A.noᴴ)).re = _
  rw [trace_mul_cycle, trace_mul_cycle A.no, ← Complex.add_re, ← trace_add, ← add_mul,
    A.complete, one_mul]

omit [DecidableEq D] in
lemma branch_nonneg (K : Op D) : 0 ≤ (trace (sandwich K x.live)).re :=
  (Complex.nonneg_iff.mp (x.positive.mul_mul_conjTranspose_same K).trace_nonneg).1

/-- Absorbed spins give a negative raw outcome. -/
def raw : Prob :=
  ⟨(trace (sandwich A.yes x.live)).re, branch_nonneg x _, by
    linarith only [split_live A x, x.bounded, branch_nonneg x A.no]⟩

/-! ## B. Conditioning on a noisy report -/

/-- Unnormalized conditional matrix when the report has likelihoods
`a` and `b` given negative and positive raw outcomes respectively. -/
def weighted (a b : Prob) : Op D :=
  (a : ℝ) • sandwich A.no x.live + (b : ℝ) • sandwich A.yes x.live

lemma weighted_positive (a b : Prob) : PosSemidef (weighted A x a b) :=
  ((x.positive.mul_mul_conjTranspose_same A.no).smul a.2.1).add
    ((x.positive.mul_mul_conjTranspose_same A.yes).smul b.2.1)

lemma weighted_bound (a b : Prob) :
    (trace (weighted A x a b)).re ≤ (Receptor.mix (raw A x) a b : ℝ) := by
  simp only [weighted, trace_add, trace_smul, Complex.add_re, Complex.real_smul,
    Complex.re_ofReal_mul, Receptor.mix, raw]
  have h := mul_le_mul_of_nonneg_left x.bounded a.2.1
  rw [← split_live A x] at h
  linarith only [h]

/-- Impossible outcomes are assigned the zero live matrix. -/
def condition (a b : Prob) : Memory D :=
  ⟨(Receptor.mix (raw A x) a b : ℝ)⁻¹ • weighted A x a b,
    (weighted_positive A x a b).smul (inv_nonneg.mpr (Receptor.mix _ _ _).2.1), by
      rw [trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
      exact (mul_le_mul_of_nonneg_left (weighted_bound A x a b)
        (inv_nonneg.mpr (Receptor.mix _ _ _).2.1)).trans (inv_mul_le_one)⟩

/-- Quantum Bayes identity including zero-probability histories. -/
lemma recover (a b : Prob) :
    (Receptor.mix (raw A x) a b : ℝ) • (condition A x a b).live = weighted A x a b := by
  by_cases h : (Receptor.mix (raw A x) a b : ℝ) = 0
  · rw [h, zero_smul, eq_comm, ← (weighted_positive A x a b).trace_eq_zero_iff]
    have hn := Complex.nonneg_iff.mp (weighted_positive A x a b).trace_nonneg
    exact Complex.ext (le_antisymm ((weighted_bound A x a b).trans_eq h) hn.1) hn.2.symm
  · exact smul_inv_smul₀ h _

/-- Likelihood of a given Boolean outcome. -/
def likelihood (a : Prob) (y : Bool) : Prob :=
  if y then a else ⟨1 - (a : ℝ), sub_nonneg.mpr a.2.2, sub_le_self _ a.2.1⟩

lemma report_law (a b : Prob) (y : Bool) :
    likelihood (Receptor.mix (raw A x) a b) y =
      Receptor.mix (raw A x) (likelihood a y) (likelihood b y) := by
  cases y
  · apply Subtype.ext
    simp only [likelihood, Bool.false_eq_true, ↓reduceIte, Receptor.mix]
    ring
  · rfl

/-- Forgetting a noisy report recovers exactly the nonselective measurement. -/
lemma forget_report (a b : Prob) :
    (∑ y : Bool, (likelihood (Receptor.mix (raw A x) a b) y : ℝ) •
      (condition A x (likelihood a y) (likelihood b y)).live) =
        sandwich A.no x.live + sandwich A.yes x.live := by
  simp only [Fintype.sum_bool, report_law, recover]
  simp only [weighted, likelihood,
    Bool.false_eq_true, ↓reduceIte, sub_smul, one_smul]
  abel

/-! ## C. Adaptive quantum memory -/

/-- Parameters of an open spin evolution between two reports. -/
structure IntervalData (D J R : Type*) [Fintype D] where
  energy : Op D
  hermitian : energyᴴ = energy
  jumps : J → Op D
  products : R → Op D
  duration : ℝ
  nonneg : 0 ≤ duration

variable {J R : Type*} [Fintype J] [Fintype R]

/-- The conditional state is indexed by the unknown message. Controls use
the observed history, stored with the latest report first. -/
def retained (a b : Prob) (stop : List Bool → Bool) (probe : List Bool → Probe D)
    (model : List Bool → M → IntervalData D J R) :
    Protocol M (List Bool × (M → Memory D)) :=
  let update := fun (s : List Bool × (M → Memory D)) (i : M) ↦
    let d := model s.1 i
    advance d.hermitian d.jumps d.products d.nonneg (s.2 i)
  { done := fun s ↦ stop s.1
    channel := fun s i ↦ Receptor.mix (raw (probe s.1) (update s i)) a b
    next := fun s y ↦ (y :: s.1, fun i ↦
      condition (probe s.1) (update s i) (likelihood a y) (likelihood b y)) }

/-- Capacity converse for noisy classical transcripts of an evolving spin
memory. Repeated uses need not have independent hidden outcomes. -/
lemma retained_le [Fintype M] [Nonempty M] (a b : Prob) (stop : List Bool → Bool)
    (probe : List Bool → Probe D) (model : List Bool → M → IntervalData D J R)
    (initial : M → Memory D) (μ : ProbDistribution M)
    (hf : IntegrableLength (retained a b stop probe model) ([], initial)
      (fun i ↦ (μ i : ℝ))) :
    totalInfo (retained a b stop probe model) ([], initial) (fun i ↦ (μ i : ℝ)) ≤
      meanLength (retained a b stop probe model) ([], initial) (fun i ↦ (μ i : ℝ)) *
        capacity a b := by
  apply unbounded_le _ _ _ _ (fun i ↦ (μ i).2.1) hf
  intro s
  exact ⟨fun i ↦
    let d := model s.1 i
    raw (probe s.1) (advance d.hermitian d.jumps d.products d.nonneg (s.2 i)), rfl⟩

/-! ## D. A phase-sensitive memory -/

/-- Projectors onto the two opposite relative phases. -/
def phaseState (s : Bool) : Op (Fin 2) :=
  let u : ℂ := if s then 1 / 2 else -(1 / 2)
  !![1 / 2, u; u, 1 / 2]

lemma phase_square (s : Bool) :
    (phaseState s)ᴴ = phaseState s ∧ phaseState s * phaseState s = phaseState s := by
  cases s <;> constructor <;> apply Matrix.ext <;> intro i j <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [phaseState, Matrix.mul_apply, Fin.sum_univ_two]

lemma phase_trace (s : Bool) : trace (phaseState s) = 1 := by
  norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_two, phaseState]

/-- A normalized one-qubit state. -/
def phaseMemory (s : Bool) : Memory (Fin 2) :=
  ⟨phaseState s, by
    have h := posSemidef_self_mul_conjTranspose (phaseState s)
    rwa [(phase_square s).1, (phase_square s).2] at h, by
    rw [phase_trace, Complex.one_re]⟩

/-- Read the relative phase. -/
def phaseProbe : Probe (Fin 2) :=
  ⟨phaseState true, phaseState false, by
    rw [(phase_square true).1, (phase_square false).1, (phase_square true).2,
      (phase_square false).2]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [phaseState, Matrix.one_apply]⟩

/-- The same populations are compatible with perfectly distinguishable
outcomes. A diagonal population vector alone cannot predict this readout. -/
lemma distinguish_phase :
    diag (phaseMemory true).live = diag (phaseMemory false).live ∧
    (raw phaseProbe (phaseMemory true) : ℝ) = 1 ∧
    (raw phaseProbe (phaseMemory false) : ℝ) = 0 := by
  have ho : phaseState true * phaseState false = 0 := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [phaseState, Matrix.mul_apply, Fin.sum_univ_two]
  constructor
  · funext i
    fin_cases i <;> simp [diag, phaseMemory, phaseState]
  · simp only [raw, phaseProbe, phaseMemory, sandwich, ContinuousLinearMap.coe_mk',
      LinearMap.coe_mk, AddHom.coe_mk, (phase_square true).1, (phase_square true).2,
      ho, zero_mul, phase_trace, trace_zero, Complex.one_re, Complex.zero_re, and_self]

end GuessTrial.OpenSpin

end
