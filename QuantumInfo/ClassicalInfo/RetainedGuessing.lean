/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.ClassicalInfo.Guessing

/-!
# Postselection in a guessing experiment

A filter can create perfect apparent discrimination from an uninformative channel.

## i. Overview

A filter retains a trial with probability `keep i y` given input `i` and outcome `y`.
For a uniform input and identical output laws, a filter based only on the outcome preserves
the chance baseline. A filter that compares the input with the guess can instead retain
exactly the correct guesses. For independent uniform outcomes, even checking the retention
rate separately for each input fails to detect this bias.

## ii. Key results

- `DMChannel.retainedHitProb_div_le` bounds the success rate after arbitrary selection.
- `DMChannel.retainedHitProb_div_eq` calibrates selection based only on the outcome.
- `DMChannel.uniform_match_filter` exhibits perfect accuracy with equal retention by input.

## iii. Table of contents

- A. Accounting for discarded trials
- B. Outcome selection and match selection

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace DMChannel

open Finset

variable {I O : Type*} [Fintype I] [Fintype O] (C : DMChannel I O)

/-! ## A. Accounting for discarded trials -/

/-- Probability of retaining a trial under the uniform input prior. -/
def retentionProb (keep : I → O → Prob) : ℝ :=
  (∑ i, ∑ y, (keep i y : ℝ) * (C.symb_dist i y : ℝ)) / Fintype.card I

/-- Joint probability that a trial is retained and the guess is correct. -/
def retainedHitProb (keep : I → O → Prob) (g : O → I) : ℝ :=
  (∑ y, (keep (g y) y : ℝ) * (C.symb_dist (g y) y : ℝ)) / Fintype.card I

/-- Retained successes are a subset of all successes. -/
lemma retainedHitProb_le (keep : I → O → Prob) (g : O → I) :
    C.retainedHitProb keep g ≤ C.guessProb g := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sum_le_sum fun _ _ => mul_le_of_le_one_left Prob.zero_le_coe Prob.coe_le_one

variable [Nonempty I]

/-- The conditional hit rate can increase by at most the reciprocal retention rate. -/
lemma retainedHitProb_div_le (keep : I → O → Prob) (g : O → I)
    (hp : 0 < C.retentionProb keep) :
    C.retainedHitProb keep g / C.retentionProb keep ≤ C.optimalGuessProb / C.retentionProb keep :=
  div_le_div_of_nonneg_right ((C.retainedHitProb_le keep g).trans
    (C.isGreatest_guessProb.2 ⟨g, rfl⟩)) hp.le

/-! ## B. Outcome selection and match selection -/

/-- Selecting by outcome alone preserves chance performance on an uninformative channel. -/
lemma retainedHitProb_div_eq (h : ∀ i j, C.symb_dist i = C.symb_dist j) (w : O → Prob)
    (g : O → I) (hp : 0 < C.retentionProb (fun _ => w)) :
    C.retainedHitProb (fun _ => w) g / C.retentionProb (fun _ => w) =
      1 / (Fintype.card I : ℝ) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have hc : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [div_eq_iff hp.ne']
  have hw : C.retentionProb (fun _ => w) = ∑ y, (w y : ℝ) * (C.symb_dist i y : ℝ) := by
    unfold retentionProb
    simp_rw [fun j => h j i]
    rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hc]
  rw [hw, retainedHitProb]
  simp_rw [fun y => h (g y) i]
  ring

/-- Independent uniform guesses, keeping exactly the matches. Each input has the same
retention rate, yet every retained guess is correct. -/
lemma uniform_match_filter (I : Type*) [Fintype I] [Nonempty I] [DecidableEq I] :
    let C : DMChannel I I := ⟨fun _ => ProbDistribution.uniform⟩
    let keep : I → I → Prob := fun i y => if y = i then 1 else 0
    (∀ i, (∑ y, (keep i y : ℝ) * (C.symb_dist i y : ℝ)) = 1 / (Fintype.card I : ℝ)) ∧
      C.retentionProb keep = 1 / (Fintype.card I : ℝ) ∧
      C.retainedHitProb keep id / C.retentionProb keep = 1 := by
  have hc : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [retentionProb, retainedHitProb, apply_ite, ite_mul, hc]

end DMChannel
