/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import QuantumInfo.Measurements.SpinTransition

/-!
# Information in an adaptive sensor transcript

A binary readout bounds the information in an entire feedback experiment.

## i. Overview

A tree describes repeated observations of one finite message. Each branch
can choose its next experiment or stop. Only observed outcomes select
branches. The number of readings is bounded by the finite tree but may vary.
Node weights are unnormalized joint masses of a message and a prefix.
Posterior entropy is computed without division, including on null histories.
For a normalized prior, subtracting the expected residual entropy from
the initial entropy gives Shannon mutual information in nats.

## ii. Key results

- `chain` decomposes transcript information into conditional contributions.
- `adaptive_le` charges each reading only when the corresponding node is reached.
- `sensor_bound` also limits information by the entropy of the original message.

## iii. Table of contents

- A. Transcript information
- B. Conditional capacity
- C. Message and sensor limits

## iv. References

The one-use binary channel capacity is from `QuantumInfo.Measurements.BinarySensorCapacity`.
Entropy uses the natural logarithm as in `Mathlib.Analysis.SpecialFunctions.BinaryEntropy`.
-/

@[expose] public section
noncomputable section

namespace GuessTrial.BinaryChannel.Feedback

open Real

/-! ## A. Transcript information -/

/-- A finite binary observation tree. A node may use a different channel
for each earlier transcript and each value of the original message. -/
inductive Tree (M : Type*) where
  | stop
  | ask (p : M → Prob) (yes no : Tree M)

variable {M : Type*} [Fintype M]

/-- Joint masses of the message and the extended transcript after a hit. -/
def hit (w : M → ℝ) (p : M → Prob) (i : M) : ℝ := w i * (p i : ℝ)

/-- Joint masses after a miss. -/
def miss (w : M → ℝ) (p : M → Prob) (i : M) : ℝ := w i * (1 - (p i : ℝ))

/-- Mass times entropy of the posterior, defined also for impossible histories. -/
def uncertainty (w : M → ℝ) : ℝ :=
  (∑ i, negMulLog (w i)) - negMulLog (∑ i, w i)

/-- Expected posterior entropy, summed over the leaves. -/
def residual : Tree M → (M → ℝ) → ℝ
  | .stop, w => uncertainty w
  | .ask p y n, w => residual y (hit w p) + residual n (miss w p)

/-- Mutual information between the message and the complete observed transcript
in nats, for a normalized initial prior. -/
def information (t : Tree M) (w : M → ℝ) : ℝ := uncertainty w - residual t w

/-- Expected number of observations, counting only reachable nodes. -/
def length : Tree M → (M → ℝ) → ℝ
  | .stop, _ => 0
  | .ask p y n, w => (∑ i, w i) + length y (hit w p) + length n (miss w p)

/-- The contribution of one node to the information chain rule. -/
def step (w : M → ℝ) (p : M → Prob) : ℝ :=
  negMulLog (∑ i, hit w p i) + negMulLog (∑ i, miss w p i) -
    negMulLog (∑ i, w i) - ∑ i, w i * binEntropy (p i)

lemma split_entropy (x y : ℝ) :
    negMulLog (x * y) + negMulLog (x * (1 - y)) =
      negMulLog x + x * binEntropy y := by
  rw [negMulLog_mul, negMulLog_mul, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

/-- Conditional information adds along the observed paths. No independence
or positivity of the probability of an individual transcript is required. -/
lemma chain (w : M → ℝ) (p : M → Prob) (y n : Tree M) :
    information (.ask p y n) w = step w p +
      information y (hit w p) + information n (miss w p) := by
  have h : ∑ i, (negMulLog (hit w p i) + negMulLog (miss w p i)) =
      ∑ i, (negMulLog (w i) + w i * binEntropy (p i)) :=
    Finset.sum_congr rfl fun i _ ↦ split_entropy _ _
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h
  simp only [information, uncertainty, residual, step]
  linarith only [h]

/-! ## B. Conditional capacity -/

lemma mass_split (w : M → ℝ) (p : M → Prob) :
    (∑ i, hit w p i) + (∑ i, miss w p i) = ∑ i, w i := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold hit miss
  ring

lemma step_prior (μ : ProbDistribution M) (p : M → Prob) :
    step (fun i ↦ (μ i : ℝ)) p = finiteInfo μ p := by
  have h := mass_split (fun i ↦ (μ i : ℝ)) p
  rw [μ.normalized] at h
  rw [step, μ.normalized, negMulLog_one, sub_zero, eq_sub_of_add_eq' h, finiteInfo,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  rfl

lemma step_scale (w : M → ℝ) (p : M → Prob) (c : ℝ) :
    step (fun i ↦ c * w i) p = c * step w p := by
  have hy : hit (fun i ↦ c * w i) p = fun i ↦ c * hit w p i := by
    funext i
    exact mul_assoc _ _ _
  have hn : miss (fun i ↦ c * w i) p = fun i ↦ c * miss w p i := by
    funext i
    exact mul_assoc _ _ _
  rw [step, hy, hn, step]
  simp only [mul_assoc, ← Finset.mul_sum, negMulLog_mul]
  linarith only [congrArg (fun x ↦ x * negMulLog c) (mass_split w p)]

/-- Factor any nonnegative message masses into reach probability and posterior.
On a null branch the prior can be arbitrary. -/
lemma posterior [Nonempty M] (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ μ : ProbDistribution M, w = fun i ↦ (∑ j, w j) * (μ i : ℝ) := by
  classical
  have hm (i : M) : w i ≤ ∑ j, w j :=
    Finset.single_le_sum (fun j _ ↦ hw j) (Finset.mem_univ i)
  rcases (Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ hw i)).eq_or_lt with h | h
  · obtain ⟨i⟩ := ‹Nonempty M›
    refine ⟨twoPoint i i 0, ?_⟩
    funext j
    rw [← h, zero_mul]
    exact le_antisymm ((hm j).trans_eq h.symm) (hw j)
  · let μ : ProbDistribution M :=
      ⟨fun i ↦ ⟨w i / (∑ j, w j), div_nonneg (hw i) h.le, (div_le_one h).mpr (hm i)⟩,
        by
          change (∑ i, w i / (∑ j, w j)) = 1
          rw [← Finset.sum_div, div_self h.ne']⟩
    refine ⟨μ, ?_⟩
    funext i
    exact (mul_div_cancel₀ (w i) h.ne').symm

/-- Conditional trigger probabilities are mixtures of the same two endpoint
laws. The mixture may depend on the message and on the observed past. -/
def Within (a b : Prob) : Tree M → Prop
  | .stop => True
  | .ask p y n => (∃ u : M → Prob, p = fun i ↦ Receptor.mix (u i) a b) ∧
      Within a b y ∧ Within a b n

lemma step_le [Nonempty M] (a b : Prob) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i)
    (u : M → Prob) :
    step w (fun i ↦ Receptor.mix (u i) a b) ≤ (∑ i, w i) * capacity a b := by
  obtain ⟨μ, h⟩ := posterior w hw
  have hs := Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ hw i)
  conv_lhs => rw [h]
  rw [step_scale, step_prior]
  exact mul_le_mul_of_nonneg_left (finite_le μ a b u) hs

/-- Adaptive capacity converse with feedback and early stopping. Information
is bounded by the expected number of readings times one-use capacity. -/
lemma adaptive_le [Nonempty M] {a b : Prob} (t : Tree M) (ht : Within a b t)
    (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) :
    information t w ≤ length t w * capacity a b := by
  induction t generalizing w with
  | stop => simp [information, residual, length]
  | ask p y n hy hn =>
    obtain ⟨⟨u, rfl⟩, h₁, h₂⟩ := ht
    rw [chain, length, add_mul, add_mul]
    exact add_le_add (add_le_add (step_le a b w hw u)
      (hy h₁ _ (fun i ↦ mul_nonneg (hw i) (Receptor.mix (u i) a b).2.1)))
      (hn h₂ _ (fun i ↦ mul_nonneg (hw i) (sub_nonneg.mpr (Receptor.mix (u i) a b).2.2)))

/-! ## C. Message and sensor limits -/

/-- Posterior entropy scales by the probability of the observed history. -/
lemma uncertainty_scale (μ : ProbDistribution M) (c : ℝ) :
    uncertainty (fun i ↦ c * (μ i : ℝ)) = c * ∑ i, negMulLog (μ i : ℝ) := by
  rw [uncertainty, ← Finset.mul_sum, μ.normalized, mul_one]
  simp only [negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    μ.normalized, one_mul, add_sub_cancel_left]

lemma residual_nonneg [Nonempty M] (t : Tree M) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ residual t w := by
  induction t generalizing w with
  | stop =>
    obtain ⟨μ, h⟩ := posterior w hw
    rw [residual, h, uncertainty_scale]
    exact mul_nonneg (Finset.sum_nonneg fun i _ ↦ hw i)
      (Finset.sum_nonneg fun i _ ↦ negMulLog_nonneg (μ i).2.1 (μ i).2.2)
  | ask p y n hy hn =>
    rw [residual]
    exact add_nonneg (hy _ fun i ↦ mul_nonneg (hw i) (p i).2.1)
      (hn _ fun i ↦ mul_nonneg (hw i) (sub_nonneg.mpr (p i).2.2))

/-- A detector acts on the underlying event probabilities at every node.
The two subtrees are selected by the observed binary report. -/
def detect (a b : Prob) : Tree M → Tree M
  | .stop => .stop
  | .ask p y n => .ask (fun i ↦ Receptor.mix (p i) a b) (detect a b y) (detect a b n)

omit [Fintype M] in
lemma detect_within (a b : Prob) (t : Tree M) : Within a b (detect a b t) := by
  induction t with
  | stop => exact True.intro
  | ask p y n hy hn => exact ⟨⟨p, rfl⟩, hy, hn⟩

/-- The transcript cannot contain more information than the original
message or the capacity budget of all readings actually taken. -/
lemma sensor_bound [Nonempty M] (a b : Prob) (t : Tree M) (μ : ProbDistribution M) :
    information (detect a b t) (fun i ↦ (μ i : ℝ)) ≤
      min (∑ i, negMulLog (μ i : ℝ))
        (length (detect a b t) (fun i ↦ (μ i : ℝ)) * capacity a b) := by
  apply le_min _ (adaptive_le _ (detect_within a b t) _ (fun i ↦ (μ i).2.1))
  rw [information, uncertainty, μ.normalized, negMulLog_one, sub_zero]
  exact sub_le_self _ (residual_nonneg _ _ fun i ↦ (μ i).2.1)

end GuessTrial.BinaryChannel.Feedback

end
