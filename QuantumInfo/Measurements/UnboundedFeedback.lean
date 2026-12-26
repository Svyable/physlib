/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Convex.Jensen
public import QuantumInfo.Measurements.SpinRecombination

/-!
# Feedback with unbounded stopping times

Conditional binary calibration bounds the information in a transcript of integrable length.

## i. Overview

A common state records the report history or sufficient data for it. It
specifies the conditional trigger probability for each possible message.
Stopping can depend on the state. The message alphabet is finite. No uniform
deterministic bound on the number of observations is imposed.

Information is the increasing limit over finite transcript prefixes.
Expected length is used under a boundedness hypothesis on truncated means.
The unused capacity at one deadline lower bounds that at every later one.
This gives a certificate for the error from truncating the transcript.

## ii. Key results

- `info_limit` needs no moment assumption on length.
- `unbounded_le` charges one capacity per expected reading.
- `tail_bound` estimates the information beyond a deterministic deadline.

## iii. Table of contents

- A. Truncated experiments
- B. Infinite horizon
- C. Truncation error

## iv. References

The conditional entropy calculation uses `QuantumInfo.Measurements.FeedbackInformation`.
All information quantities are in nats.
-/

@[expose] public section
noncomputable section

namespace GuessTrial.BinaryChannel.Feedback

open Real Filter
open scoped Topology

/-! ## A. Truncated experiments -/

/-- A state records all information needed to specify the conditional law for
each message. The state after a report can include a family of quantum memories.
The stopping decision is determined by the common observation history. -/
structure Protocol (M S : Type*) where
  done : S → Bool
  channel : S → M → Prob
  next : S → Bool → S

variable {M S : Type*} (P : Protocol M S)

/-- The finite observation tree seen with a deadline of `n` further readings. -/
def cut : ℕ → S → Tree M
  | 0, _ => .stop
  | n + 1, s => if P.done s then .stop else
      .ask (P.channel s) (cut n (P.next s true)) (cut n (P.next s false))

/-- Each history permits a different mixture for each message. -/
def Calibrated (a b : Prob) : Prop :=
  ∀ s, ∃ u : M → Prob, P.channel s = fun i ↦ Receptor.mix (u i) a b

lemma cut_within {a b : Prob} (h : Calibrated P a b) (n : ℕ) (s : S) :
    Within a b (cut P n s) := by
  induction n generalizing s with
  | zero => exact True.intro
  | succ n ih =>
    rw [cut]
    split
    · exact True.intro
    · exact ⟨h s, ih _, ih _⟩

variable [Fintype M] [Nonempty M]

lemma step_nonneg (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) (p : M → Prob) : 0 ≤ step w p := by
  obtain ⟨μ, h⟩ := posterior w hw
  conv_rhs => rw [h]
  rw [step_scale, step_prior, finiteInfo]
  apply mul_nonneg (Finset.sum_nonneg fun i _ ↦ hw i)
  apply sub_nonneg.mpr
  exact strictConcave_binEntropy.concaveOn.le_map_sum (p := fun i ↦ (p i : ℝ))
    (fun i _ ↦ (μ i).2.1) μ.normalized (fun i _ ↦ (p i).2)

/-- More observations never decrease the information about the original message. -/
lemma info_mono (s : S) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Monotone (fun n ↦ information (cut P n s) w) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing s w with
  | zero =>
    simp only [cut]
    split
    · exact le_rfl
    · rw [chain]
      simpa only [information, residual, sub_self, add_zero] using
        step_nonneg w hw (P.channel s)
  | succ n ih =>
    simp only [cut]
    split
    · exact le_rfl
    · rw [chain, chain]
      exact add_le_add (add_le_add le_rfl
        (ih _ _ (fun i ↦ mul_nonneg (hw i) (P.channel s i).2.1)))
        (ih _ _ (fun i ↦ mul_nonneg (hw i) (sub_nonneg.mpr (P.channel s i).2.2)))

omit [Nonempty M] in
lemma length_mono (s : S) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Monotone (fun n ↦ length (cut P n s) w) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing s w with
  | zero =>
    simp only [cut]
    split
    · exact le_rfl
    · simp only [length, add_zero]
      exact Finset.sum_nonneg fun i _ ↦ hw i
  | succ n ih =>
    simp only [cut]
    split
    · exact le_rfl
    · rw [length, length]
      exact add_le_add (add_le_add le_rfl
        (ih _ _ (fun i ↦ mul_nonneg (hw i) (P.channel s i).2.1)))
        (ih _ _ (fun i ↦ mul_nonneg (hw i) (sub_nonneg.mpr (P.channel s i).2.2)))

/-! ## B. Infinite horizon -/

/-- Information of the stopped transcript, defined by its increasing
finite-prefix limit. No finite expected length is needed for this definition. -/
def totalInfo (s : S) (w : M → ℝ) : ℝ := ⨆ n, information (cut P n s) w

/-- Expected number of readings for a protocol with bounded truncated means. -/
def meanLength (s : S) (w : M → ℝ) : ℝ := ⨆ n, length (cut P n s) w

/-- Finite mean without a deterministic deadline. -/
def IntegrableLength (s : S) (w : M → ℝ) : Prop :=
  BddAbove (Set.range (fun n ↦ length (cut P n s) w))

lemma info_limit (s : S) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Tendsto (fun n ↦ information (cut P n s) w) atTop (𝓝 (totalInfo P s w)) := by
  apply tendsto_atTop_ciSup (info_mono P s w hw)
  refine ⟨uncertainty w, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact sub_le_self _ (residual_nonneg _ _ hw)

omit [Nonempty M] in
lemma length_limit (s : S) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) (hf : IntegrableLength P s w) :
    Tendsto (fun n ↦ length (cut P n s) w) atTop (𝓝 (meanLength P s w)) :=
  tendsto_atTop_ciSup (length_mono P s w hw) hf

/-- Feedback and finite-mean unbounded stopping obey the same capacity bound. -/
lemma unbounded_le {a b : Prob} (hc : Calibrated P a b) (s : S) (w : M → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hf : IntegrableLength P s w) :
    totalInfo P s w ≤ meanLength P s w * capacity a b :=
  le_of_tendsto_of_tendsto' (info_limit P s w hw)
    ((length_limit P s w hw hf).mul_const _) fun n ↦
      adaptive_le _ (cut_within P hc n s) w hw

/-! ## C. Truncation error -/

/-- Unused capacity accumulates monotonically along the truncations. -/
lemma deficit_mono {a b : Prob} (hc : Calibrated P a b) (s : S) (w : M → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    Monotone (fun n ↦ length (cut P n s) w * capacity a b - information (cut P n s) w) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing s w with
  | zero =>
    rw [cut, length, zero_mul, show information .stop w = 0 by
      simp [information, residual], sub_zero, sub_nonneg]
    exact adaptive_le _ (cut_within P hc _ _) w hw
  | succ n ih =>
    have hy := ih (P.next s true) (hit w (P.channel s))
      (fun i ↦ mul_nonneg (hw i) (P.channel s i).2.1)
    have hn := ih (P.next s false) (miss w (P.channel s))
      (fun i ↦ mul_nonneg (hw i) (sub_nonneg.mpr (P.channel s i).2.2))
    by_cases h : P.done s = true
    · simp only [cut, h, ↓reduceIte, le_refl]
    · rw [cut, ite_eq_right h, cut, ite_eq_right h, length, length, chain, chain]
      linarith only [hy, hn]

/-- A finite computation certifies the information still unseen, with no
tail regularity assumption beyond integrability. -/
lemma tail_bound {a b : Prob} (hc : Calibrated P a b) (s : S) (w : M → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hf : IntegrableLength P s w) (n : ℕ) :
    totalInfo P s w - information (cut P n s) w ≤
      (meanLength P s w - length (cut P n s) w) * capacity a b := by
  have ht := ((length_limit P s w hw hf).mul_const (capacity a b)).sub (info_limit P s w hw)
  have he : length (cut P n s) w * capacity a b - information (cut P n s) w ≤
      meanLength P s w * capacity a b - totalInfo P s w :=
    ge_of_tendsto ht ((eventually_ge_atTop n).mono fun _ h ↦ deficit_mono P hc s w hw h)
  linarith only [he]

omit [Nonempty M] in
/-- The probability of taking a further reading is the increment of the
truncated mean. Finite mean forces these tail probabilities to vanish. -/
lemma increment_limit (s : S) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hf : IntegrableLength P s w) :
    Tendsto (fun n ↦ length (cut P (n + 1) s) w - length (cut P n s) w) atTop (𝓝 0) := by
  have ht := length_limit P s w hw hf
  simpa only [Function.comp_def, sub_self] using (ht.comp (tendsto_add_atTop_nat 1)).sub ht

end GuessTrial.BinaryChannel.Feedback

end
