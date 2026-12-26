/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.MeasuredHolevo

/-!
# Accessible information at an unbounded stopping time

Sharp prior, survival and affine bounds for a receiver with quantum memory.

## i. Overview

The strategy chooses a measurement at each terminal history. We take the
supremum over all finite outcome alphabets and strategies. At a finite
cut, unfinished paths keep their posterior uncertainty. Passing to the
limit gives a prior bound even when the mean length diverges.

The survival bound uses an integrable stopping time. A geometric example
attains it for every survival probability using equal detector endpoints.
The universal region allows arbitrary encodings and immediate stopping.

## ii. Key results

- `accessible_diag` proves exact attainability on diagonal states.
- `accessible_loss` uses the cumulative loss of the retained spin model.
- `accessible_sharp` witnesses equality without a deterministic deadline.
- `receiver_iff` characterizes the admissible rate and offset pairs.

## iii. Table of contents

- A. Two converse bounds
- B. Optimization over readouts
- C. Survival and cumulative loss
- D. Exact attainment without a deadline
- E. The operational region
- F. Sharpness

## iv. References

The stopping and spectral bounds in `QuantumInfo.Measurements.AffineHolevo`.
-/

@[expose] public section

noncomputable section

namespace GuessTrial.OpenSpin.Holevo

open BinaryChannel BinaryChannel.Feedback Real Filter
open scoped Topology

/-! ## A. Two converse bounds -/

section

variable {M S D Y : Type} [Fintype M] [Nonempty M] [Fintype D] [DecidableEq D] [Nonempty D]
    [Fintype Y] [DecidableEq Y] (P : Protocol M S) (x : S → M → Memory D)

omit [Nonempty D] in
lemma paid_prior (n : ℕ) (s : S) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) :
    paid P (fun t ↦ chi (x t)) n s w ≤ Feedback.residual (cut P n s) w := by
  induction n generalizing s w with
  | zero =>
    simp only [paid, cut]
    split
    · exact chi_prior _ _ hw
    · exact residual_nonneg _ _ hw
  | succ n ih =>
    simp only [paid, cut]
    split
    · exact chi_prior _ _ hw
    · exact add_le_add (ih _ _ (hit_nonneg hw _)) (ih _ _ (miss_nonneg hw _))

/-- No finite mean or almost sure termination is needed for the label cap. -/
lemma joint_prior (s : S) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) :
    joint P x s w ≤ uncertainty w := by
  apply le_of_tendsto' (joint_limit P x s w hw)
  intro n
  rw [partialInfo, information]
  linarith only [paid_prior P x n s w hw]

/-- Transcript information plus the terminal measurement's conditional gain. -/
def readout (Λ : S → POVM Y (D ⊕ Unit)) (s : S) (w : M → ℝ) : ℝ :=
  totalInfo P s w + value P (fun t ↦ measured (Λ t) (x t)) s w

lemma readout_le (Λ : S → POVM Y (D ⊕ Unit)) (s : S) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) :
    readout P x Λ s w ≤ joint P x s w := by
  have hb := memory_bound x
  have hr : Bounded (fun t ↦ measured (Λ t) (x t)) (log 2 + log (Fintype.card D)) :=
    ⟨hb.1, fun t v hv ↦ ⟨(measured_bounds _ _ v hv).1,
      (measured_bounds _ _ v hv).2.trans (hb.2 t v hv).2⟩⟩
  exact add_le_add le_rfl (le_of_tendsto_of_tendsto' (value_limit P _ hr s w hw)
    (value_limit P _ hb s w hw) (fun n ↦
      paid_le P _ _ (fun t v hv ↦ (measured_bounds (Λ t) (x t) v hv).2) n s w hw))

/-! ## B. Optimization over readouts -/

/-- All attainable information values for arbitrary finite outcome alphabets.
The receiver may change the measurement with the terminal history. -/
def attainable (s : S) (w : M → ℝ) : Set ℝ :=
  {z | ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (Λ : S → POVM A (D ⊕ Unit)),
    readout P x Λ s w = z}

/-- Accessible information for this protocol and terminal quantum memory. -/
def accessible (s : S) (w : M → ℝ) : ℝ := sSup (attainable P x s w)

lemma upper (s : S) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) :
    joint P x s w ∈ upperBounds (attainable P x s w) := by
  rintro _ ⟨A, inst, dec, Λ, rfl⟩
  exact readout_le P x Λ s w hw

lemma accessible_le (s : S) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) :
    accessible P x s w ≤ joint P x s w := by
  refine csSup_le ?_ (upper P x s w hw)
  exact ⟨_, D ⊕ Unit, inferInstance, inferInstance, fun _ ↦ basis _, rfl⟩

lemma readout_le_accessible (Λ : S → POVM Y (D ⊕ Unit)) (s : S) (w : M → ℝ)
    (hw : ∀ i, 0 ≤ w i) : readout P x Λ s w ≤ accessible P x s w :=
  le_csSup (s := attainable P x s w) ⟨_, upper P x s w hw⟩
    ⟨Y, inferInstance, inferInstance, Λ, rfl⟩

/-- Diagonal conditional states permit one fixed optimal basis measurement. -/
lemma accessible_diag (hx : ∀ t i, (x t i).live.IsDiag)
    (s : S) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) :
    accessible P x s w = joint P x s w := by
  refine (accessible_le P x s w hw).antisymm ?_
  have he : (fun t ↦ measured (basis (D ⊕ Unit)) (x t)) = fun t ↦ chi (x t) :=
    funext fun t ↦ funext (measured_diag (x t) (hx t))
  have h := readout_le_accessible P x (fun _ ↦ basis (D ⊕ Unit)) s w hw
  rw [readout, he] at h
  exact h

/-! ## C. Survival and cumulative loss -/

/-- The prior and the survival budget constrain the same receiver. -/
lemma accessible_envelope {a b : Prob} (hc : Feedback.Calibrated P a b) (s : S) (w : M → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) (hf : IntegrableLength P s w) :
    let q := value P (fun t ↦ liveMass (x t)) s w
    accessible P x s w ≤ min (uncertainty w)
      (meanLength P s w * capacity a b + binEntropy q + q * log (Fintype.card D)) :=
  (accessible_le P x s w hw).trans
    (le_min (joint_prior P x s w hw) (envelope P x hc s w hw hn hf))

/-- For a bank starting fully live, the limit of cumulative recombination
loss controls every history-dependent terminal measurement. -/
lemma accessible_loss {J R : Type} [Fintype J] [Fintype R]
    (a b : Prob) (stop : List Bool → Bool) (probe : List Bool → Probe D)
    (model : List Bool → M → IntervalData D J R) (s : Bank D M)
    (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) (h₀ : liveMass s.2 w = 1)
    (hf : IntegrableLength (retained a b stop probe model) s w) :
    let Q := retained a b stop probe model
    ∃ loss : ℝ, loss ∈ Set.Icc (0 : ℝ) 1 ∧
      Tendsto (fun n ↦ absorbed a b stop probe model n s w) atTop (𝓝 loss) ∧
      accessible Q Prod.snd s w ≤ min (uncertainty w)
        (meanLength Q s w * capacity a b +
          binEntropy (1 - loss) + (1 - loss) * log (Fintype.card D)) := by
  obtain ⟨l, hl, ht, hb⟩ := loss_envelope a b stop probe model s w hw hn h₀ hf
  exact ⟨l, hl, ht, (accessible_le _ _ _ _ hw).trans (le_min (joint_prior _ _ _ _ hw) hb)⟩

/-! ## D. Exact attainment without a deadline -/

omit [Nonempty D] in
lemma alphabet_diag (i : Option D) : (alphabet i).live.IsDiag := by
  cases i
  · exact Matrix.isDiag_zero
  · exact Matrix.isDiag_diagonal _

/-- Every survival probability is attained by a common readout of the
live modes and the loss symbol under a geometric stopping rule. -/
lemma accessible_sharp (q p : Prob) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) :
    let Q := extended (M := Option D) p p p
    let s := some (Feedback.Tree.stop : Feedback.Tree (Option D))
    let w := allocation (D := D) q
    let y := fun _ : Option (Feedback.Tree (Option D)) ↦ alphabet (D := D)
    IntegrableLength Q s w ∧ NoDeadline Q s w ∧
      value Q (fun t ↦ liveMass (y t)) s w = (q : ℝ) ∧
      accessible Q y s w = binEntropy q + (q : ℝ) * log (Fintype.card D) := by
  obtain ⟨hf, hu, hl, he⟩ := envelope_sharp (D := D) q p hp hp'
  rw [(capacity_zero_iff p p).mpr rfl, mul_zero, zero_add] at he
  refine ⟨hf, hu, hl, ?_⟩
  rw [accessible_diag _ (fun _ ↦ alphabet) (fun _ ↦ alphabet_diag) _ _ (allocation_nonneg q)]
  exact he

end

/-! ## E. The operational region -/

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] (a b : Prob)

/-- Universal rate and intercept for a receiver optimizing its finite POVM. -/
def ReceiverBound (D : Type) [Fintype D] [DecidableEq D] (a b : Prob) (c B : ℝ) : Prop :=
  ∀ (M S : Type) [Fintype M] [Nonempty M] (P : Protocol M S) (x : S → M → Memory D)
    (s : S) (w : M → ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
    Feedback.Calibrated P a b → IntegrableLength P s w →
    accessible P x s w ≤ meanLength P s w * c + B

/-- A receiver can always ignore the terminal measurement. Thus its rate
also bounds the joint quantity up to a fixed memory allowance. -/
lemma receiver_rate {c B : ℝ} (h : ReceiverBound D a b c B) : capacity a b ≤ c := by
  apply slope_le (D := D) (B := B + (log 2 + log (Fintype.card D))) a b
  intro M S _ _ P x s w hw hn hp hf
  let y := fun (_ : S) (_ : M) ↦ alphabet (D := D) none
  have ht := h M S P y s w hw hn hp hf
  rw [accessible_diag P y (fun _ _ ↦ alphabet_diag none) s w hw] at ht
  have hm := le_of_tendsto' (value_limit P _ (memory_bound x) s w hw)
    (fun n ↦ paid_bound P _ (memory_bound x) n s w hw)
  rw [mass, hn, one_mul] at hm
  rw [joint, ← add_assoc]
  exact add_le_add ((transcript_le P y s w hw).trans ht) hm

/-- Immediate release of the memory forces the additive constant. -/
lemma receiver_offset {c B : ℝ} (h : ReceiverBound D a b c B) :
    log ((Fintype.card D : ℝ) + 1) ≤ B := by
  let P : Protocol (Option D) Unit := ⟨fun _ ↦ true, fun _ _ ↦ Receptor.mix a a b,
    fun _ _ ↦ ()⟩
  obtain ⟨q, hq⟩ := peak_chi (D := D)
  let w := allocation (D := D) q
  have he (n : ℕ) : cut P n () = .stop := by cases n <;> rfl
  have hf : IntegrableLength P () w := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    simp only [he, length, le_refl]
  have hb := h _ _ P (fun _ ↦ alphabet) () w (allocation_nonneg q) (allocation_sum q)
    (fun _ ↦ ⟨fun _ ↦ a, rfl⟩) hf
  rw [accessible_diag P (fun _ ↦ alphabet) (fun _ ↦ alphabet_diag) () w
    (allocation_nonneg q)] at hb
  have hp (n : ℕ) : paid P (fun _ ↦ chi alphabet) n () w = chi alphabet w := by
    cases n <;> rfl
  simp only [joint, totalInfo, value, meanLength, he, hp, length, information,
    Feedback.residual, sub_self, ciSup_const, zero_add, zero_mul] at hb
  exact hq.symm.trans_le hb

/-! ## F. Sharpness -/

/-- Optimizing the receiver and taking the joint entropy converse give
exactly the same universal affine bounds. -/
lemma receiver_iff (c B : ℝ) :
    ReceiverBound D a b c B ↔ capacity a b ≤ c ∧ log ((Fintype.card D : ℝ) + 1) ≤ B := by
  refine ⟨fun h ↦ ⟨receiver_rate a b h, receiver_offset a b h⟩, ?_⟩
  intro h M S _ _ P x s w hw hn hp hf
  exact (accessible_le P x s w hw).trans
    (((affine_iff (D := D) a b c B).mpr h) M S P x s w hw hn hp hf)

end GuessTrial.OpenSpin.Holevo

end
