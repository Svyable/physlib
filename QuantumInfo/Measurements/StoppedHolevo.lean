/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.HolevoMixing
public import QuantumInfo.Measurements.TerminalReward

/-!
# Stopped Holevo information

The terminal quantum memory contributes a survival-weighted correction to the transcript bound.

## i. Overview

We use the classical-quantum chain rule form, namely the information of
the classical transcript plus the sum of the conditional Holevo quantities
at actual terminal histories. A finite prefix withholds memory from the
unfinished paths. The resulting limit needs no fixed deadline.

The calibrated binary channel constrains the classical reports. Terminal
spin states may be arbitrary functions of the message and common history.
A single absorbing sector accounts for missing trace.

## ii. Key results

- `sandwich_bound` separates the flag and the live dimension term.
- `stopped_le` charges capacity per expected reading plus terminal information.
- `joint_tail` bounds the error using remaining length and unfinished mass.
- `stopped_uniform` handles message-independent loss at each history.

## iii. Table of contents

- A. Terminal charges
- B. Stopped bounds

## iv. References

The finite memory inequalities come from `QuantumInfo.Measurements.HolevoMixing`.
The limits use `QuantumInfo.Measurements.TerminalReward` and
`QuantumInfo.Measurements.UnboundedFeedback`.
-/

@[expose] public section
noncomputable section

namespace GuessTrial.OpenSpin.Holevo

open BinaryChannel BinaryChannel.Feedback Real Filter
open scoped Topology

/-! ## A. Terminal charges -/

variable {D M S : Type*} [Fintype D] [DecidableEq D] [Nonempty D] [Fintype M] [Nonempty M]
    (P : Protocol M S) (x : S → M → Memory D)

omit [DecidableEq D] [Nonempty D] [Nonempty M] in
lemma live_bound : Bounded (fun t ↦ liveMass (x t)) 1 := by
  refine ⟨zero_le_one, fun t w hw ↦ ⟨?_, ?_⟩⟩
  · exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (alive (x t i)).2.1
  · rw [mul_one]
    exact live_le _ _ hw

omit [DecidableEq D] [Nonempty D] in
lemma flag_bound : Bounded (fun t ↦ flag (x t)) (log 2) :=
  ⟨log_nonneg (by norm_num), fun t w hw ↦
    ⟨step_nonneg w hw (fun i ↦ alive (x t i)), flag_le _ _ hw⟩⟩

omit [DecidableEq D] in
lemma log_dim : 0 ≤ log (Fintype.card D) :=
  log_nonneg (by exact_mod_cast Fintype.card_pos (α := D))

lemma memory_bound :
    Bounded (fun t ↦ chi (x t)) (log 2 + log (Fintype.card D)) := by
  refine ⟨add_nonneg (log_nonneg (by norm_num)) log_dim, fun t w hw ↦
    ⟨chi_nonneg _ _ hw, ?_⟩⟩
  rw [mul_add]
  exact (chi_le _ _ hw).trans (add_le_add (flag_le _ _ hw)
    (mul_le_mul_of_nonneg_right (live_le _ _ hw) log_dim))

/-- The classical-quantum chain rule form of the stopped Holevo information.
The history selects the ensemble for the final spin readout. -/
def joint (s : S) (w : M → ℝ) : ℝ :=
  totalInfo P s w + value P (fun t ↦ chi (x t)) s w

/-- At a deadline the receiver gets the prefix and the memory only on paths
that have already stopped. -/
def partialInfo (s : S) (w : M → ℝ) (n : ℕ) : ℝ :=
  information (cut P n s) w + paid P (fun t ↦ chi (x t)) n s w

lemma joint_limit (s : S) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Tendsto (partialInfo P x s w) atTop (𝓝 (joint P x s w)) :=
  (info_limit P s w hw).add (value_limit P _ (memory_bound x) s w hw)

/-! ## B. Stopped bounds -/

/-- Exact separation of the observed transcript, the recombination flag,
and the maximum additional information of the surviving quantum memory. -/
lemma sandwich_bound (s : S) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) :
    let base := totalInfo P s w + value P (fun t ↦ flag (x t)) s w
    base ≤ joint P x s w ∧ joint P x s w ≤ base +
      value P (fun t ↦ liveMass (x t)) s w * log (Fintype.card D) := by
  have hf := value_limit P _ (flag_bound x) s w hw
  have hl := value_limit P _ (live_bound x) s w hw
  have hc := value_limit P _ (memory_bound x) s w hw
  have h₁ := le_of_tendsto_of_tendsto' hf hc (fun n ↦
    paid_le P _ _ (fun t v hv ↦ flag_le_chi (x t) v hv) n s w hw)
  have h₂ := le_of_tendsto_of_tendsto' hc (hf.add (hl.mul_const (log (Fintype.card D))))
    (fun n ↦ by
      have h := paid_le P (fun t ↦ chi (x t))
        (fun t v ↦ flag (x t) v * 1 + liveMass (x t) v * log (Fintype.card D))
        (fun t v hv ↦ by rw [mul_one]; exact chi_le _ _ hv) n s w hw
      rwa [paid_linear, mul_one] at h)
  dsimp only [joint]
  constructor <;> linarith only [h₁, h₂]

/-- Capacity converse with the actual expected live mass at stopping.
There is no deterministic upper bound on the number of measurements. -/
lemma stopped_le {a b : Prob} (hc : Feedback.Calibrated P a b) (s : S)
    (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) (hf : IntegrableLength P s w) :
    joint P x s w ≤ meanLength P s w * capacity a b +
      value P (fun t ↦ flag (x t)) s w +
      value P (fun t ↦ liveMass (x t)) s w * log (Fintype.card D) :=
  (sandwich_bound P x s w hw).2.trans
    (add_le_add (add_le_add (unbounded_le P hc s w hw hf) le_rfl) le_rfl)

/-- A finite calculation bounds the remaining transcript and terminal
memory information with separate tail factors. -/
lemma joint_tail {a b : Prob} (hc : Feedback.Calibrated P a b) (s : S)
    (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) (hf : IntegrableLength P s w) (n : ℕ) :
    joint P x s w - partialInfo P x s w n ≤
      (meanLength P s w - length (cut P n s) w) * capacity a b +
      (length (cut P (n + 1) s) w - length (cut P n s) w) *
        (log 2 + log (Fintype.card D)) := by
  rw [joint, partialInfo, add_sub_add_comm]
  exact add_le_add (tail_bound P hc s w hw hf n)
    (value_tail P _ (memory_bound x) s w hw hf n)

/-- Message-independent loss conditional on each history removes the flag
term even when survival varies across histories. -/
lemma stopped_uniform {a b : Prob} (hc : Feedback.Calibrated P a b) (s : S)
    (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) (hf : IntegrableLength P s w)
    (hq : ∀ t, ∃ q, ∀ i, alive (x t i) = q) :
    joint P x s w ≤ meanLength P s w * capacity a b +
      value P (fun t ↦ liveMass (x t)) s w * log (Fintype.card D) := by
  have h (t : S) (v : M → ℝ) : flag (x t) v = 0 := by
    obtain ⟨q, he⟩ := hq t
    simp only [flag, he, constant_step]
  have he : value P (fun t ↦ flag (x t)) s w = 0 := by
    apply tendsto_nhds_unique (value_limit P _ (flag_bound x) s w hw)
    have hz (n : ℕ) : paid P (fun t ↦ flag (x t)) n s w = 0 := by
      clear hw hf
      induction n generalizing s w with
      | zero => simp [paid, h]
      | succ n ih => simp [paid, h, ih]
    simp only [hz]
    exact tendsto_const_nhds
  simpa only [he, add_zero] using stopped_le P x hc s w hw hf

end GuessTrial.OpenSpin.Holevo

end
