/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.Inference

/-!
# Inferring state separation after selective reporting

A lower bound on retention of incorrect guesses limits the effect of selection.

## i. Overview

The unknown state label and the receiver's measurement outcome can both affect
whether a trial is reported. Suppose every incorrect guess is reported with
probability at least `r`. From the joint retained hit and miss probabilities
`H` and `F`, one can recover a lower bound `r H / (F + r H)` on success before
selection. Common rescaling cancels, so only the ratio of the two masses matters.
These are population probabilities. Finite samples require separate uncertainty bounds.

## ii. Key results

- `POVM.corrected_le_guessProbability` bounds success before selection.
- `POVM.corrected_eq_guessProbability` gives equality for uniform thinning of misses.
- `POVM.exists_separated_of_selection` recovers a state separation witness.

## iii. Table of contents

- A. Retained trials
- B. State separation after selection

## iv. References

The final step uses the inverse guessing bound in `QuantumInfo.Measurements.Inference`.
-/

@[expose] public section

noncomputable section

namespace POVM

variable {X d : Type*} [Fintype X] [Fintype d] [DecidableEq d]

/-! ## A. Retained trials -/

/-- Joint probability of retaining a trial and guessing its label correctly.
The arguments to `keep` are the actual label and the guess, in that order. -/
def retainedHits (M : POVM X d) (p : ProbDistribution X) (ρ : X → MState d)
    (keep : X → X → Prob) : ℝ :=
  ∑ x, (p x : ℝ) * (M.measure (ρ x) x : ℝ) * (keep x x : ℝ)

/-- Joint probability of retaining a trial and guessing its label incorrectly. -/
def retainedMisses [DecidableEq X] (M : POVM X d) (p : ProbDistribution X)
    (ρ : X → MState d) (keep : X → X → Prob) : ℝ :=
  ∑ x, (p x : ℝ) * ∑ y ∈ Finset.univ.erase x,
    (M.measure (ρ x) y : ℝ) * (keep x y : ℝ)

lemma retainedHits_le_guessProbability (M : POVM X d) (p : ProbDistribution X)
    (ρ : X → MState d) (keep : X → X → Prob) :
    M.retainedHits p ρ keep ≤ M.guessProbability p ρ := by
  unfold retainedHits guessProbability
  exact Finset.sum_le_sum fun x _ ↦
    mul_le_of_le_one_right (mul_nonneg (p x).2.1 (M.measure (ρ x) x).2.1) (keep x x).2.2

/-- A common lower bound on the probability of retaining each miss also
bounds the retained mass of all misses. -/
lemma retainedMisses_ge [DecidableEq X] (M : POVM X d) (p : ProbDistribution X)
    (ρ : X → MState d) (keep : X → X → Prob) {r : ℝ}
    (hk : ∀ x y, y ≠ x → r ≤ (keep x y : ℝ)) :
    (1 - M.guessProbability p ρ) * r ≤ M.retainedMisses p ρ keep := by
  unfold retainedMisses guessProbability
  rw [← p.normalized, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [show (p x : ℝ) - (p x : ℝ) * (M.measure (ρ x) x : ℝ) =
    (p x : ℝ) * (1 - (M.measure (ρ x) x : ℝ)) by rw [mul_sub, mul_one], mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (p x).2.1
  rw [← (M.measure (ρ x)).normalized, ← Finset.sum_erase_eq_sub (Finset.mem_univ x),
    Finset.sum_mul]
  exact Finset.sum_le_sum fun y hy ↦
    mul_le_mul_of_nonneg_left (hk x y (Finset.mem_erase.mp hy).1) (M.measure (ρ x) y).2.1

/-! ## B. State separation after selection -/

/-- Inverse correction for selective reporting. When the hit and miss masses
are `H` and `F`, the unfiltered success probability is at least `r H / (F + r H)`. -/
lemma corrected_le_guessProbability [DecidableEq X] (M : POVM X d)
    (p : ProbDistribution X) (ρ : X → MState d) (keep : X → X → Prob)
    {r : ℝ} (hr : 0 ≤ r) (hk : ∀ x y, y ≠ x → r ≤ (keep x y : ℝ))
    (hd : 0 < M.retainedMisses p ρ keep + r * M.retainedHits p ρ keep) :
    r * M.retainedHits p ρ keep /
      (M.retainedMisses p ρ keep + r * M.retainedHits p ρ keep) ≤ M.guessProbability p ρ := by
  have hlo : 0 ≤ M.guessProbability p ρ :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (p x).2.1 (M.measure (ρ x) x).2.1
  have hhi : M.guessProbability p ρ ≤ 1 := by
    rw [guessProbability, ← p.normalized]
    exact Finset.sum_le_sum fun x _ ↦ mul_le_of_le_one_right (p x).2.1 (M.measure (ρ x) x).2.2
  rw [div_le_iff₀ hd]
  have h₁ := mul_le_mul_of_nonneg_left (M.retainedHits_le_guessProbability p ρ keep)
    (mul_nonneg (sub_nonneg.mpr hhi) hr)
  have h₂ := mul_le_mul_of_nonneg_left (M.retainedMisses_ge p ρ keep hk) hlo
  linarith only [h₁, h₂]

/-- Exact recovery for a rule keeping all hits and a fixed fraction of misses.
The correction requires a positive denominator. -/
lemma corrected_eq_guessProbability [DecidableEq X] (M : POVM X d)
    (p : ProbDistribution X) (ρ : X → MState d) (keep : X → X → Prob)
    {r : ℝ} (hh : ∀ x, (keep x x : ℝ) = 1) (hm : ∀ x y, y ≠ x → (keep x y : ℝ) = r)
    (hd : 0 < M.retainedMisses p ρ keep + r * M.retainedHits p ρ keep) :
    r * M.retainedHits p ρ keep /
      (M.retainedMisses p ρ keep + r * M.retainedHits p ρ keep) = M.guessProbability p ρ := by
  have hit : M.retainedHits p ρ keep = M.guessProbability p ρ := by
    simp only [retainedHits, hh, mul_one, guessProbability]
  have miss : M.retainedMisses p ρ keep = (1 - M.guessProbability p ρ) * r := by
    unfold retainedMisses guessProbability
    rw [← p.normalized, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have row : ∑ y ∈ Finset.univ.erase x, (M.measure (ρ x) y : ℝ) * (keep x y : ℝ) =
        (1 - (M.measure (ρ x) x : ℝ)) * r := by
      rw [← (M.measure (ρ x)).normalized, ← Finset.sum_erase_eq_sub (Finset.mem_univ x),
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun y hy ↦ by rw [hm x y (Finset.mem_erase.mp hy).1]
    rw [row]
    ring
  rw [div_eq_iff hd.ne', hit, miss]
  ring

/-- The corrected hit fraction gives a witness even when retention depends
on both the hidden label and the receiver's outcome. -/
lemma exists_separated_of_selection [DecidableEq X] (M : POVM X d)
    (p : ProbDistribution X) (ρ : X → MState d) (keep : X → X → Prob)
    {r : ℝ} (hr : 0 ≤ r) (hk : ∀ x y, y ≠ x → r ≤ (keep x y : ℝ))
    (hd : 0 < M.retainedMisses p ρ keep + r * M.retainedHits p ρ keep)
    (a : X) (ha : ∀ x, (p x : ℝ) ≤ (p a : ℝ)) (hp : (p a : ℝ) < 1) :
    ∃ x, x ≠ a ∧ (r * M.retainedHits p ρ keep /
      (M.retainedMisses p ρ keep + r * M.retainedHits p ρ keep) - (p a : ℝ)) /
        (1 - (p a : ℝ)) ≤ TrDistance (ρ x) (ρ a) := by
  obtain ⟨x, hx, h⟩ := M.exists_separated_of_guess p ρ a ha hp
  have hs := M.corrected_le_guessProbability p ρ keep hr hk hd
  exact ⟨x, hx, (div_le_div_of_nonneg_right
    (sub_le_sub hs le_rfl) (sub_nonneg.mpr hp.le)).trans h⟩

end POVM

end
