/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.AccessibleStopped

/-!
# Optimizing measurement strategies at growing deadlines

Interchange the optimal readout and the unbounded stopping limit.

## i. Overview

A fixed receiver collects a transcript and, on completed histories,
a measurement result. The difference between the joint information and
its readout is a sum of nonnegative local gaps. It increases at each cut.
This yields a uniform error estimate, even if the receiver changes at
every cutoff and no strategy attains the supremum.

## ii. Key results

- `read_error` bounds each readout tail by the joint tail.
- `deadline_limit` proves convergence without assuming a finite mean.
- `deadline_tail` gives a duration estimate when the mean is finite.

## iii. Table of contents

- A. Truncated readout
- B. Optimization and limit

## iv. References

The joint tail estimate from `QuantumInfo.Measurements.StoppedHolevo`.
-/

@[expose] public section

noncomputable section

namespace GuessTrial.OpenSpin.Holevo

open BinaryChannel BinaryChannel.Feedback Real Filter
open scoped Topology

/-! ## A. Truncated readout -/

variable {M S D Y : Type} [Fintype M] [Nonempty M] [Fintype D] [DecidableEq D] [Nonempty D]
    [Fintype Y] [DecidableEq Y] (P : Protocol M S) (x : S → M → Memory D)

/-- Only histories already stopped by the cutoff receive a memory measurement. -/
def prefixRead (Λ : S → POVM Y (D ⊕ Unit)) (s : S) (w : M → ℝ) (n : ℕ) : ℝ :=
  information (cut P n s) w + paid P (fun t ↦ measured (Λ t) (x t)) n s w

lemma read_limit (Λ : S → POVM Y (D ⊕ Unit)) (s : S) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Tendsto (prefixRead P x Λ s w) atTop (𝓝 (readout P x Λ s w)) := by
  have hb := memory_bound x
  have hr : Bounded (fun t ↦ measured (Λ t) (x t)) (log 2 + log (Fintype.card D)) :=
    ⟨hb.1, fun t v hv ↦ ⟨(measured_bounds _ _ v hv).1,
      (measured_bounds _ _ v hv).2.trans (hb.2 t v hv).2⟩⟩
  exact (info_limit P s w hw).add (value_limit P _ hr s w hw)

/-- The unmeasured entropy gap bounds every readout tail simultaneously.
No integrability hypothesis is used in this comparison. -/
lemma read_error (Λ : S → POVM Y (D ⊕ Unit)) (s : S) (w : M → ℝ)
    (hw : ∀ i, 0 ≤ w i) (n : ℕ) :
    prefixRead P x Λ s w n ≤ readout P x Λ s w ∧
      readout P x Λ s w - prefixRead P x Λ s w n ≤ joint P x s w - partialInfo P x s w n := by
  let f := fun t ↦ measured (Λ t) (x t)
  let g := fun t ↦ chi (x t)
  have hr := read_limit P x Λ s w hw
  constructor
  · apply ge_of_tendsto hr
    filter_upwards [eventually_ge_atTop n] with k hk
    exact add_le_add (info_mono P s w hw hk)
      (paid_mono P f (fun t v hv ↦ (measured_bounds _ _ _ hv).1) s w hw hk)
  · suffices h : partialInfo P x s w n - prefixRead P x Λ s w n ≤
        joint P x s w - readout P x Λ s w by linarith
    apply ge_of_tendsto ((joint_limit P x s w hw).sub hr)
    filter_upwards [eventually_ge_atTop n] with k hk
    have hm := paid_mono P (fun t v ↦ g t v * 1 + f t v * (-1))
      (fun t v hv ↦ by
        simp only [mul_one, mul_neg, ← sub_eq_add_neg]
        exact sub_nonneg.mpr (measured_bounds _ _ _ hv).2) s w hw hk
    have he (j : ℕ) : paid P g j s w - paid P f j s w =
        paid P (fun t v ↦ g t v * 1 + f t v * (-1)) j s w := by
      rw [paid_linear]
      ring
    simp only [partialInfo, prefixRead, add_sub_add_left_eq_sub]
    exact (he n).trans_le (hm.trans_eq (he k).symm)

/-! ## B. Optimization and limit -/

/-- Best receiver at deadline n, allowing a fresh finite alphabet at each cutoff. -/
def deadline (s : S) (w : M → ℝ) (n : ℕ) : ℝ :=
  sSup {z | ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (Λ : S → POVM A (D ⊕ Unit)),
    prefixRead P x Λ s w n = z}

lemma deadline_error (s : S) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) (n : ℕ) :
    deadline P x s w n ≤ accessible P x s w ∧
      accessible P x s w - deadline P x s w n ≤ joint P x s w - partialInfo P x s w n := by
  let T := {z | ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (Λ : S → POVM A (D ⊕ Unit)),
    prefixRead P x Λ s w n = z}
  have hb : accessible P x s w ∈ upperBounds T := by
    rintro _ ⟨A, inst, dec, Λ, rfl⟩
    exact (read_error P x Λ s w hw n).1.trans (readout_le_accessible P x Λ s w hw)
  constructor
  · exact csSup_le (s := T) ⟨_, D ⊕ Unit, inferInstance, inferInstance, fun _ ↦ basis _, rfl⟩ hb
  · rw [sub_le_iff_le_add]
    apply csSup_le
    · exact ⟨_, D ⊕ Unit, inferInstance, inferInstance, fun _ ↦ basis _, rfl⟩
    rintro _ ⟨A, inst, dec, Λ, rfl⟩
    exact (sub_le_iff_le_add.mp (read_error P x Λ s w hw n).2).trans
      (add_le_add le_rfl (le_csSup (s := T) ⟨_, hb⟩ ⟨A, inst, dec, Λ, rfl⟩))

/-- Optimization commutes with the increasing cutoff, including infinite mean length. -/
lemma deadline_limit (s : S) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Tendsto (deadline P x s w) atTop (𝓝 (accessible P x s w)) := by
  have ht := (joint_limit P x s w hw).const_sub (joint P x s w)
  have hl := ht.const_sub (accessible P x s w)
  rw [sub_self, sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun n ↦ sub_le_comm.mp (deadline_error P x s w hw n).2)
    (fun n ↦ (deadline_error P x s w hw n).1)

lemma deadline_tail {a b : Prob} (hc : Feedback.Calibrated P a b) (s : S)
    (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) (hf : IntegrableLength P s w) (n : ℕ) :
    accessible P x s w - deadline P x s w n ≤
      (meanLength P s w - length (cut P n s) w) * capacity a b +
      (length (cut P (n + 1) s) w - length (cut P n s) w) *
        (log 2 + log (Fintype.card D)) :=
  (deadline_error P x s w hw n).2.trans (joint_tail P x hc s w hw hf n)

end GuessTrial.OpenSpin.Holevo

end
