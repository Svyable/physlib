/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.ClassicalInfo.Channel

/-!
# Guessing a uniformly distributed input

A finite channel permits better than chance guessing exactly when its output law varies with
the input.

## i. Overview

A source chooses one of finitely many preparations uniformly. The observer sees an outcome
`y` and guesses `g y`. For example, the output law can be the distribution of a fixed
measurement on the prepared state. The observer can use any function of the outcome.

Maximizing the likelihood separately at each outcome gives an attainable bound. At the
chance baseline, every row must equal the column maxima at every outcome. This establishes
a converse that requires optimal guessing. A single poor decoder can miss real differences.

## ii. Key results

- `DMChannel.isGreatest_guessProb` gives the exact optimum and proves attainment.
- `DMChannel.optimalGuessProb_eq_iff` characterizes channels with no guessing advantage.
- `DMChannel.rankScore_eq_of_constant` calibrates any scoring rule on ranks.

## iii. Table of contents

- A. Guessing probability
- B. The chance baseline
- C. Scores for ranked guesses

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace DMChannel

open Finset

variable {I O : Type*} [Fintype I] [Fintype O] [Nonempty I] (C : DMChannel I O)

/-! ## A. Guessing probability -/

/-- Probability of a correct guess under the uniform prior. For output `y` the only
successful input is `g y`. -/
def guessProb (g : O → I) : ℝ :=
  (∑ y, (C.symb_dist (g y) y : ℝ)) / Fintype.card I

/-- Sum of the largest likelihoods at each outcome, weighted by the uniform prior. -/
def optimalGuessProb : ℝ :=
  (∑ y, univ.sup' univ_nonempty fun i => (C.symb_dist i y : ℝ)) / Fintype.card I

/-- Maximum likelihood decoding is optimal, including when several inputs tie. -/
lemma isGreatest_guessProb : IsGreatest (Set.range C.guessProb) C.optimalGuessProb := by
  constructor
  · have h (y : O) := exists_mem_eq_sup' univ_nonempty
      (fun i => (C.symb_dist i y : ℝ))
    choose g _ hg using h
    exact ⟨g, by simp only [guessProb, optimalGuessProb, hg]⟩
  · rintro _ ⟨g, rfl⟩
    exact div_le_div_of_nonneg_right
      (sum_le_sum fun y _ => le_sup' (fun i => (C.symb_dist i y : ℝ)) (mem_univ (g y)))
      (Nat.cast_nonneg _)

/-- If every output law is bounded by a common reference law scaled by `k`, no decoder
can improve on chance by a factor greater than `k`. -/
lemma optimalGuessProb_le (q : ProbDistribution O) (k : ℝ)
    (h : ∀ i y, (C.symb_dist i y : ℝ) ≤ k * (q y : ℝ)) :
    C.optimalGuessProb ≤ k / (Fintype.card I : ℝ) := by
  obtain ⟨g, hg⟩ := C.isGreatest_guessProb.1
  rw [← hg, guessProb]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ y, k * (q y : ℝ) := sum_le_sum fun y _ => h (g y) y
    _ = k := by rw [← mul_sum, q.normalized, mul_one]

/-! ## B. The chance baseline -/

/-- When all inputs give the same output law, every decoder performs at chance. -/
lemma guessProb_eq_of_constant (h : ∀ i j, C.symb_dist i = C.symb_dist j) (g : O → I) :
    C.guessProb g = 1 / (Fintype.card I : ℝ) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  unfold guessProb
  simp_rw [fun y => h (g y) i, ProbDistribution.normalized]

/-- Optimal guessing is at chance precisely when the output law is input independent. -/
lemma optimalGuessProb_eq_iff :
    C.optimalGuessProb = 1 / (Fintype.card I : ℝ) ↔ ∀ i j, C.symb_dist i = C.symb_dist j := by
  constructor
  · intro h
    have hc : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    unfold optimalGuessProb at h
    have hs := (div_left_inj₀ hc).mp h
    have he (i : I) (y : O) : (C.symb_dist i y : ℝ) =
        univ.sup' univ_nonempty (fun j => (C.symb_dist j y : ℝ)) :=
      (sum_eq_sum_iff_of_le (s := univ) (fun z _ =>
        le_sup' (fun j => (C.symb_dist j z : ℝ)) (mem_univ i))).mp
        ((C.symb_dist i).normalized.trans hs.symm) y (mem_univ _)
    exact fun i j => ProbDistribution.ext fun y => Prob.ext ((he i y).trans (he j y).symm)
  · intro h
    obtain ⟨g, hg⟩ := C.isGreatest_guessProb.1
    exact hg.symm.trans (C.guessProb_eq_of_constant h g)

/-! ## C. Scores for ranked guesses -/

/-- Expected score when `order y r` is the input placed at rank `r` after observing `y`.
The equivalence requires each input to occur exactly once. -/
def rankScore {R : Type*} [Fintype R] (order : O → R ≃ I) (score : R → ℝ) : ℝ :=
  ∑ r, score r * C.guessProb (fun y => order y r)

/-- Every input is assigned a unique rank, so the rank probabilities sum to one. -/
lemma sum_guessProb_eq_one {R : Type*} [Fintype R] (order : O → R ≃ I) :
    ∑ r, C.guessProb (fun y => order y r) = 1 := by
  have hc : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [guessProb, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]
  simp_rw [fun y => (order y).sum_comp (fun i => (C.symb_dist i y : ℝ))]
  rw [sum_comm]
  simp [hc]

/-- With a common output law, the expected score is the arithmetic mean of the rank scores. -/
lemma rankScore_eq_of_constant {R : Type*} [Fintype R] (order : O → R ≃ I) (score : R → ℝ)
    (h : ∀ i j, C.symb_dist i = C.symb_dist j) :
    C.rankScore order score = (∑ r, score r) / (Fintype.card I : ℝ) := by
  simp only [rankScore, C.guessProb_eq_of_constant h, div_eq_mul_inv, one_mul, ← sum_mul]

end DMChannel
