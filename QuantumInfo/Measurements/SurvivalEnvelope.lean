/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.RecombinationHolevo

/-!
# Stopped information at fixed overall survival

The survival probability alone bounds the memory term by binary entropy plus live dimension cost.

## i. Overview

First pool the two-outcome flag distributions at the terminal histories
of a finite prefix. Their total mass tends to one for a finite mean
stopping time. Continuity handles the endpoints of zero and full survival.
A supporting line for binary entropy then gives the dimension-only version,
which counts one extra state for the absorbing sector.

## ii. Key results

- `flag_envelope` bounds the conditional flag information by binary entropy.
- `envelope` gives the survival-dependent stopped information bound.
- `dimension_le` eliminates the survival probability.
- `loss_envelope` uses the limit of the physical recombination losses.

## iii. Table of contents

- A. Pooling the flags
- B. Survival-only converse

## iv. References

This uses the stopping bounds from `QuantumInfo.Measurements.StoppedHolevo`
and the entropy tangent from `QuantumInfo.Measurements.BinarySensorCapacity`.
-/

@[expose] public section
noncomputable section

namespace GuessTrial.OpenSpin.Holevo

open BinaryChannel BinaryChannel.Feedback Real Filter
open scoped Topology

/-! ## A. Pooling the flags -/

/-- Entropy of a binary flag with total mass `m` and live mass `q`,
weighted by the total mass. -/
def binary (m q : ℝ) : ℝ := negMulLog q + negMulLog (m - q) - negMulLog m

lemma as_binary (m q : ℝ) :
    uncertainty (fun b : Bool ↦ if b then q else m - q) = binary m q := by
  simp [uncertainty, binary]

lemma binary_pool {m n q r : ℝ} (hq : 0 ≤ q) (hm : q ≤ m) (hr : 0 ≤ r) (hn : r ≤ n) :
    binary m q + binary n r ≤ binary (m + n) (q + r) := by
  let v : Bool → Bool → ℝ := fun b y ↦
    if b then (if y then q else m - q) else (if y then r else n - r)
  have hv (b y : Bool) : 0 ≤ v b y := by
    cases b <;> cases y <;> simp [v, hq, hr, hm, hn]
  have h := pool_uncertainty v hv (fun _ ↦ 1) (fun _ ↦ zero_le_one)
  have he : (fun y ↦ ∑ i, (1 : ℝ) * v i y) =
      fun y : Bool ↦ if y then q + r else (m + n) - (q + r) := by
    funext y
    cases y <;> simp [v]
    ring
  rw [he, as_binary, Fintype.sum_bool, one_mul, one_mul] at h
  rw [← as_binary m q, ← as_binary n r]
  exact h

variable {M D S : Type*} [Fintype M] [Fintype D]
  (P : Protocol M S) (x : S → M → Memory D)

lemma single_flag (s : S) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) :
    flag (x s) w ≤ binary (mass s w) (liveMass (x s) w) := by
  have h := mass_split w (fun i ↦ alive (x s i))
  rw [flag, step, eq_sub_of_add_eq' h]
  exact sub_le_self _ (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i)
    (binEntropy_nonneg (alive (x s i)).2.1 (alive (x s i)).2.2))

lemma paid_live (n : ℕ) (s : S) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ paid P (fun t ↦ liveMass (x t)) n s w ∧
      paid P (fun t ↦ liveMass (x t)) n s w ≤ paid P mass n s w := by
  refine ⟨?_, paid_le P _ _ (fun _ _ h ↦ live_le _ _ h) n s w hw⟩
  refine le_trans ?_ (paid_mono P _ (fun t v h ↦ ((live_bound x).2 t v h).1)
    s w hw (Nat.zero_le n))
  simp only [paid]
  split
  · exact ((live_bound x).2 s w hw).1
  · exact le_rfl

lemma paid_flag (n : ℕ) (s : S) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) :
    paid P (fun t ↦ flag (x t)) n s w ≤
      binary (paid P mass n s w) (paid P (fun t ↦ liveMass (x t)) n s w) := by
  induction n generalizing s w with
  | zero =>
    rw [paid, paid, paid]
    split
    · exact single_flag x s w hw
    · simp [binary]
  | succ n ih =>
    rw [paid, paid, paid]
    split
    · exact single_flag x s w hw
    · have hy := paid_live P x n (P.next s true) _ (hit_nonneg hw (P.channel s))
      have hn := paid_live P x n (P.next s false) _ (miss_nonneg hw (P.channel s))
      exact (add_le_add (ih _ _ (hit_nonneg hw _)) (ih _ _ (miss_nonneg hw _))).trans
        (binary_pool hy.1 hy.2 hn.1 hn.2)

/-! ## B. Survival-only converse -/

variable [Nonempty M]

/-- When only the overall survival probability is known, all information
from the flag is bounded by its unconditional binary entropy. -/
lemma flag_envelope (s : S) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) (hf : IntegrableLength P s w) :
    value P (fun t ↦ flag (x t)) s w ≤ binEntropy (value P (fun t ↦ liveMass (x t)) s w) := by
  have hm := mass_limit P s w hw hf
  have hq := value_limit P _ (live_bound x) s w hw
  have hu := ((continuous_negMulLog.continuousAt.tendsto.comp hq).add
    (continuous_negMulLog.continuousAt.tendsto.comp (hm.sub hq))).sub
    (continuous_negMulLog.continuousAt.tendsto.comp hm)
  have he := le_of_tendsto_of_tendsto' (value_limit P _ (flag_bound x) s w hw) hu
    (fun n ↦ paid_flag P x n s w hw)
  simpa only [mass, hn, negMulLog_one, sub_zero,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub] using he

variable [DecidableEq D] [Nonempty D]

/-- A bound using only the mean number of readings and the probability
of a live spin at termination. -/
lemma envelope {a b : Prob} (hc : Feedback.Calibrated P a b) (s : S) (w : M → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) (hf : IntegrableLength P s w) :
    let q := value P (fun t ↦ liveMass (x t)) s w
    joint P x s w ≤ meanLength P s w * capacity a b +
      binEntropy q + q * log (Fintype.card D) :=
  (stopped_le P x hc s w hw hf).trans
    (add_le_add (add_le_add le_rfl (flag_envelope P x s w hw hn hf)) le_rfl)

omit [DecidableEq D] [Nonempty D] [Nonempty M] in
lemma live_interval (s : S) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) (hf : IntegrableLength P s w) :
    value P (fun t ↦ liveMass (x t)) s w ∈ Set.Icc (0 : ℝ) 1 := by
  have hq := value_limit P _ (live_bound x) s w hw
  refine ⟨ge_of_tendsto' hq (fun n ↦ (paid_live P x n s w hw).1), ?_⟩
  have h := le_of_tendsto_of_tendsto' hq (mass_limit P s w hw hf)
    (fun n ↦ (paid_live P x n s w hw).2)
  rwa [mass, hn] at h

omit [DecidableEq D] in
lemma envelope_peak :
    binEntropy ((Fintype.card D : ℝ) / (Fintype.card D + 1)) +
      ((Fintype.card D : ℝ) / (Fintype.card D + 1)) * log (Fintype.card D) =
      log ((Fintype.card D : ℝ) + 1) := by
  let d : ℝ := Fintype.card D
  have hd : 0 < d := by unfold d; positivity
  have hp : 0 < d + 1 := by positivity
  change binEntropy (d / (d + 1)) + d / (d + 1) * log d = _
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    show 1 - d / (d + 1) = 1 / (d + 1) by field_simp; ring]
  simp only [negMulLog_def, log_div hd.ne' hp.ne', log_div one_ne_zero hp.ne', log_one]
  change _ = log (d + 1)
  field_simp
  ring

/-- Counting one orthogonal absorbing mode gives the global dimension bound. -/
lemma dimension_le {a b : Prob} (hc : Feedback.Calibrated P a b) (s : S)
    (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) (hf : IntegrableLength P s w) :
    joint P x s w ≤ meanLength P s w * capacity a b + log ((Fintype.card D : ℝ) + 1) := by
  have hd : 0 < (Fintype.card D : ℝ) := by positivity
  have he : center (-log (Fintype.card D)) =
      (Fintype.card D : ℝ) / (Fintype.card D + 1) := by
    rw [center, exp_neg, exp_log hd]
    field_simp
  have ht := tangent (-log (Fintype.card D)) (live_interval P x s w hw hn hf)
  rw [he] at ht
  have hb := envelope P x hc s w hw hn hf
  dsimp only at hb
  linarith only [ht, hb, envelope_peak (D := D)]

/-- For an initially live bank the limit of the actual interval losses
determines the survival-only bound, including the information of the flag. -/
lemma loss_envelope {J R : Type*} [Fintype J] [Fintype R]
    (a b : Prob) (stop : List Bool → Bool) (probe : List Bool → Probe D)
    (model : List Bool → M → IntervalData D J R) (s : Bank D M)
    (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) (h₀ : liveMass s.2 w = 1)
    (hf : IntegrableLength (retained a b stop probe model) s w) :
    let P := retained a b stop probe model
    ∃ loss : ℝ, loss ∈ Set.Icc (0 : ℝ) 1 ∧
      Tendsto (fun n ↦ absorbed a b stop probe model n s w) atTop (𝓝 loss) ∧
      joint P Prod.snd s w ≤ meanLength P s w * capacity a b +
        binEntropy (1 - loss) + (1 - loss) * log (Fintype.card D) := by
  let P := retained a b stop probe model
  have hc : Feedback.Calibrated P a b := fun t ↦
    ⟨fun i ↦ raw (probe t.1) (priorSpin model t i), rfl⟩
  have ht := absorbed_limit a b stop probe model s w hw hf
  dsimp only at ht
  rw [h₀] at ht
  have hq := live_interval P Prod.snd s w hw hn hf
  refine ⟨_, ⟨sub_nonneg.mpr hq.2, sub_le_self _ hq.1⟩, ht, ?_⟩
  rw [sub_sub_cancel]
  exact envelope P Prod.snd hc s w hw hn hf

end GuessTrial.OpenSpin.Holevo

end
