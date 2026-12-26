/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.RetainedGuessing

/-!
# Sequential tests for selectively reported quantum guesses

A trace-distance model controls the chance of crossing a fixed score threshold.

## i. Overview

A trial yields a reported hit, a reported miss, or a discard. The score starts
at one and is multiplied by `u`, `v`, or one respectively. Fix the multipliers
and threshold before observing the data. For every history, the model must
bound the unfiltered success probability by `b` and retain each miss with
probability at least `r`. Trials may depend on earlier outcomes.

Choose the reward and penalty so that `(u - 1) b ≤ (1 - v) (1 - b) r`.
For any finite horizon, the probability of reaching threshold `T > 0` at
any time through that horizon is at most `1 / T`. The proof uses the three
branches of the conditional law directly, including the discarded trials.

## ii. Key results

- `GuessTrial.mean_le_one` derives the conditional score bound from the quantum model.
- `GuessTrial.crossing_le` bounds the probability of ever crossing in a finite run.

## iii. Table of contents

- A. Conditional trials
- B. Monitoring the score

## iv. References

The proof uses the guessing bound in `QuantumInfo.Measurements.Inference` and
the retained masses in `QuantumInfo.Measurements.RetainedGuessing`.
-/

@[expose] public section

noncomputable section

/-! ## A. Conditional trials -/

/-- One trial conditional on the past. The reporting probability can depend
on both the hidden label and the guess. -/
structure GuessTrial (X d : Type*) [Fintype X] [Fintype d] [DecidableEq d] where
  prior : ProbDistribution X
  state : X → MState d
  readout : POVM X d
  keep : X → X → Prob

namespace GuessTrial

variable {X d : Type*} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d]

/-- A hit or miss is reported. The third outcome records a discarded trial. -/
inductive Outcome where
  | hit
  | miss
  | discard
  deriving DecidableEq

open Outcome

/-- Conditional probability of a reported hit. -/
def hits (q : GuessTrial X d) : ℝ :=
  q.readout.retainedHits q.prior q.state q.keep

/-- Conditional probability of a reported miss. -/
def misses (q : GuessTrial X d) : ℝ :=
  q.readout.retainedMisses q.prior q.state q.keep

/-- The three branch probabilities are nonnegative. -/
lemma valid (q : GuessTrial X d) :
    0 ≤ q.hits ∧ 0 ≤ q.misses ∧ 0 ≤ 1 - q.hits - q.misses := by
  have hf : q.misses ≤ 1 - q.readout.guessProbability q.prior q.state := by
    unfold misses POVM.retainedMisses POVM.guessProbability
    rw [← q.prior.normalized, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    calc
      _ ≤ (q.prior x : ℝ) * ∑ y ∈ Finset.univ.erase x, (q.readout.measure (q.state x) y : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦
          mul_le_of_le_one_right (q.readout.measure (q.state x) y).2.1 (q.keep x y).2.2)
          (q.prior x).2.1
      _ = _ := by
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ x), ProbDistribution.normalized,
          mul_sub, mul_one]
  have hh : q.hits ≤ q.readout.guessProbability q.prior q.state :=
    q.readout.retainedHits_le_guessProbability q.prior q.state q.keep
  refine ⟨?_, ?_, by linarith only [hf, hh]⟩
  · exact Finset.sum_nonneg fun x _ ↦
      mul_nonneg (mul_nonneg (q.prior x).2.1 (q.readout.measure (q.state x) x).2.1) (q.keep x x).2.1
  · exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (q.prior x).2.1
      (Finset.sum_nonneg fun y _ ↦
        mul_nonneg (q.readout.measure (q.state x) y).2.1 (q.keep x y).2.1)

/-- The model bounds the guessing probability by `b` via a most probable label
and a trace-distance radius. Each miss has retention probability at least `r`. -/
def Within (q : GuessTrial X d) (b r : ℝ) : Prop :=
  (∀ x y, y ≠ x → r ≤ (q.keep x y : ℝ)) ∧
  ∃ (a : X) (δ : ℝ), (∀ x, (q.prior x : ℝ) ≤ (q.prior a : ℝ)) ∧
    (∀ x, x ≠ a → TrDistance (q.state x) (q.state a) ≤ δ) ∧
    (q.prior a : ℝ) + (1 - (q.prior a : ℝ)) * δ ≤ b

/-- With a calibrated reward for a hit and a penalty for a miss, a discard
leaves the score unchanged and the conditional mean multiplier is at most one. -/
lemma mean_le_one (q : GuessTrial X d) {b r u v : ℝ} (hq : q.Within b r)
    (hr : 0 ≤ r) (hu : 1 ≤ u) (hv : v ≤ 1)
    (hc : (u - 1) * b ≤ (1 - v) * ((1 - b) * r)) :
    q.hits * u + q.misses * v + (1 - q.hits - q.misses) ≤ 1 := by
  obtain ⟨hk, a, δ, ha, hd, hb⟩ := hq
  have hs := (q.readout.guessProbability_le q.prior q.state a ha hd).trans hb
  have hh : q.hits ≤ b :=
    (q.readout.retainedHits_le_guessProbability q.prior q.state q.keep).trans hs
  have hf : (1 - b) * r ≤ q.misses :=
    (mul_le_mul_of_nonneg_right (sub_le_sub le_rfl hs) hr).trans
      (q.readout.retainedMisses_ge q.prior q.state q.keep hk)
  linarith only [hc, mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hv)]

/-! ## B. Monitoring the score -/

/-- Score after the given history, stored most recent trial first. -/
def score (u v : ℝ) (h : List Outcome) : ℝ :=
  u ^ h.count hit * v ^ h.count miss

/-- Probability of reaching `T` now or in the next `n` trials. At each node
the conditional trial can depend on the entire observed history. -/
def crossing (trial : List Outcome → GuessTrial X d) (u v T : ℝ) :
    ℕ → List Outcome → ℝ
  | 0, h => if T ≤ score u v h then 1 else 0
  | n + 1, h => if T ≤ score u v h then 1 else
      (trial h).hits * crossing trial u v T n (hit :: h) +
      (trial h).misses * crossing trial u v T n (miss :: h) +
      (1 - (trial h).hits - (trial h).misses) * crossing trial u v T n (discard :: h)

/-- Finite-horizon maximal inequality, conditional on any starting history. -/
lemma crossing_mul_le (trial : List Outcome → GuessTrial X d) {u v T : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hm : ∀ h, (trial h).hits * u + (trial h).misses * v +
      (1 - (trial h).hits - (trial h).misses) ≤ 1) (n : ℕ) (h : List Outcome) :
    crossing trial u v T n h * T ≤ score u v h := by
  have pos (s : List Outcome) : 0 ≤ score u v s :=
    mul_nonneg (pow_nonneg hu _) (pow_nonneg hv _)
  induction n generalizing h with
  | zero =>
    rw [crossing]
    split
    · simpa using ‹T ≤ score u v h›
    · simpa using pos h
  | succ n ih =>
    rw [crossing]
    split
    · simpa using ‹T ≤ score u v h›
    obtain ⟨hh, hf, hd⟩ := (trial h).valid
    rw [add_mul, add_mul, mul_assoc, mul_assoc (trial h).misses,
      mul_assoc (1 - (trial h).hits - (trial h).misses)]
    apply le_trans (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (ih (hit :: h)) hh)
      (mul_le_mul_of_nonneg_left (ih (miss :: h)) hf))
      (mul_le_mul_of_nonneg_left (ih (discard :: h)) hd))
    refine le_trans ?_ (mul_le_of_le_one_left (pos h) (hm h))
    apply le_of_eq
    simp [score, pow_succ]
    ring

/-- A preselected score crosses the threshold with probability at most `1 / T`
over any finite horizon, even with adaptive trials and early stopping. -/
lemma crossing_le (trial : List Outcome → GuessTrial X d) {b r u v T : ℝ}
    (model : ∀ h, (trial h).Within b r) (hr : 0 ≤ r) (hu : 1 ≤ u)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (hT : 0 < T)
    (hc : (u - 1) * b ≤ (1 - v) * ((1 - b) * r)) (n : ℕ) :
    crossing trial u v T n [] ≤ 1 / T := by
  rw [le_div_iff₀ hT]
  have hm := fun h ↦ (trial h).mean_le_one (model h) hr hu hv' hc
  simpa [score] using crossing_mul_le (T := T) trial (zero_le_one.trans hu) hv hm n []

end GuessTrial

end
