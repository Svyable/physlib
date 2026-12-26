/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.TraceDistance

/-!
# Posterior updates and guessing from quantum measurements

Trace distance controls how far a measurement can change beliefs about a state label.

## i. Overview

The label has prior distribution `p`. A fixed measurement acts on the state
associated with that label. The posterior bound weights a change in belief by
the probability of observing the outcome, allowing large updates on rare events.

When the outcomes themselves are guesses, use the state of a most probable
label as a reference. Only distances to that reference are needed. The inverse
bound concerns the true success probability over all trials.

## ii. Key results

- `POVM.posteriorMass_eq_prior_iff` characterizes indistinguishability using one prior.
- `POVM.posteriorMass_change_le` bounds evidence times the posterior change.
- `POVM.exists_separated_of_guess` recovers a lower bound on state separation.

## iii. Table of contents

- A. Belief updates
- B. Guessing and state separation

## iv. References

These estimates use the single-outcome contraction `POVM.measure_abs_sub_le`.
-/

@[expose] public section

noncomputable section

namespace POVM

variable {X Y d : Type*} [Fintype X] [Fintype Y] [Fintype d] [DecidableEq d]

/-! ## A. Belief updates -/

/-- The marginal probability of outcome `y` for a prior `p` on the state labels. -/
def outcomeMass (M : POVM Y d) (p : ProbDistribution X) (ρ : X → MState d) (y : Y) : ℝ :=
  ∑ x, (p x : ℝ) * (M.measure (ρ x) y : ℝ)

/-- Posterior mass at label `x` after observing `y`. Only positive-mass outcomes
have a conditional probability interpretation. -/
def posteriorMass (M : POVM Y d) (p : ProbDistribution X) (ρ : X → MState d)
    (y : Y) (x : X) : ℝ :=
  (p x : ℝ) * (M.measure (ρ x) y : ℝ) / M.outcomeMass p ρ y

/-- Any positive-probability outcome preserves the prior if every label
produces the same measurement distribution. -/
lemma posteriorMass_eq_prior (M : POVM Y d) (p : ProbDistribution X) (ρ : X → MState d)
    (h : ∀ u v, M.measure (ρ u) = M.measure (ρ v)) (y : Y)
    (hy : 0 < M.outcomeMass p ρ y) (x : X) :
    M.posteriorMass p ρ y x = (p x : ℝ) := by
  have he : M.outcomeMass p ρ y = (M.measure (ρ x) y : ℝ) := by
    unfold outcomeMass
    simp only [fun u ↦ h u x, ← Finset.sum_mul, ProbDistribution.normalized, one_mul]
  rw [posteriorMass, div_eq_iff hy.ne', he]

/-- For one prior with full support, preservation of every posterior already
forces the same outcome distribution for every label. Null outcomes need no
choice of conditional probabilities. -/
lemma posteriorMass_eq_prior_iff (M : POVM Y d) (p : ProbDistribution X) (ρ : X → MState d)
    (hp : ∀ x, 0 < (p x : ℝ)) :
    (∀ y, 0 < M.outcomeMass p ρ y → ∀ x, M.posteriorMass p ρ y x = (p x : ℝ)) ↔
      ∀ u v, M.measure (ρ u) = M.measure (ρ v) := by
  refine ⟨fun h ↦ ?_, fun h ↦ M.posteriorMass_eq_prior p ρ h⟩
  have same (x : X) (y : Y) : (M.measure (ρ x) y : ℝ) = M.outcomeMass p ρ y := by
    apply mul_left_cancel₀ (hp x).ne'
    by_cases hy : 0 < M.outcomeMass p ρ y
    · exact (div_eq_iff hy.ne').mp (h y hy x)
    have hn (z : X) : 0 ≤ (p z : ℝ) * (M.measure (ρ z) y : ℝ) :=
      mul_nonneg (hp z).le (M.measure (ρ z) y).2.1
    have le : (p x : ℝ) * (M.measure (ρ x) y : ℝ) ≤ M.outcomeMass p ρ y :=
      Finset.single_le_sum (fun z _ ↦ hn z) (Finset.mem_univ x)
    have hz := le_antisymm (not_lt.mp hy) ((hn x).trans le)
    rw [hz, mul_zero]
    exact le_antisymm (le.trans (not_lt.mp hy)) (hn x)
  intro u v
  apply DFunLike.ext
  intro y
  exact Subtype.ext ((same u y).trans (same v y).symm)

/-- Evidence times the posterior change is an average of pairwise likelihood
differences. This form makes the cancellation at the true label explicit. -/
lemma posteriorMass_change (M : POVM Y d) (p : ProbDistribution X) (ρ : X → MState d)
    (y : Y) (hy : 0 < M.outcomeMass p ρ y) (x : X) :
    (M.posteriorMass p ρ y x - (p x : ℝ)) * M.outcomeMass p ρ y =
      (p x : ℝ) * ∑ z, (p z : ℝ) *
        ((M.measure (ρ x) y : ℝ) - (M.measure (ρ z) y : ℝ)) := by
  rw [sub_mul, posteriorMass, div_mul_cancel₀ _ hy.ne']
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ProbDistribution.normalized,
    one_mul, outcomeMass]

private lemma sum_erase_prior [DecidableEq X] (p : ProbDistribution X) (x : X) :
    ∑ z ∈ Finset.univ.erase x, (p z : ℝ) = 1 - (p x : ℝ) := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ x), ProbDistribution.normalized]

/-- If all alternatives lie within trace distance `δ` of the state for label
`x`, the posterior shift is bounded after weighting by the outcome probability. -/
lemma posteriorMass_change_le (M : POVM Y d) (p : ProbDistribution X) (ρ : X → MState d)
    (y : Y) (hy : 0 < M.outcomeMass p ρ y) (x : X) {δ : ℝ}
    (hδ : ∀ z, z ≠ x → TrDistance (ρ x) (ρ z) ≤ δ) :
    |M.posteriorMass p ρ y x - (p x : ℝ)| * M.outcomeMass p ρ y ≤
      (p x : ℝ) * ((1 - (p x : ℝ)) * δ) := by
  classical
  rw [← abs_of_pos hy, ← abs_mul, posteriorMass_change M p ρ y hy x,
    abs_mul, abs_of_nonneg (p x).2.1]
  apply mul_le_mul_of_nonneg_left _ (p x).2.1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), sub_self, mul_zero, zero_add,
    ← sum_erase_prior p x, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z hz ↦ ?_)
  rw [abs_mul, abs_of_nonneg (p z).2.1]
  exact mul_le_mul_of_nonneg_left
    ((M.measure_abs_sub_le (ρ x) (ρ z) y).trans (hδ z (Finset.mem_erase.mp hz).1)) (p z).2.1

/-! ## B. Guessing and state separation -/

/-- The probability that a measurement whose outcomes label the hypotheses
returns the correct label. -/
def guessProbability (M : POVM X d) (p : ProbDistribution X) (ρ : X → MState d) : ℝ :=
  ∑ x, (p x : ℝ) * (M.measure (ρ x) x : ℝ)

/-- Compare every state to the state of a most probable label. The cost of
separating each alternative is weighted by its own prior probability. -/
lemma guessProbability_le_weighted [DecidableEq X] (M : POVM X d) (p : ProbDistribution X)
    (ρ : X → MState d) (a : X) (ha : ∀ x, (p x : ℝ) ≤ (p a : ℝ)) :
    M.guessProbability p ρ ≤ (p a : ℝ) +
      ∑ x ∈ Finset.univ.erase a, (p x : ℝ) * TrDistance (ρ x) (ρ a) := by
  have base : ∑ x, (p x : ℝ) * (M.measure (ρ a) x : ℝ) ≤ (p a : ℝ) := by
    calc
      _ ≤ ∑ x, (p a : ℝ) * (M.measure (ρ a) x : ℝ) :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right (ha x) (M.measure (ρ a) x).2.1
      _ = _ := by rw [← Finset.mul_sum, ProbDistribution.normalized, mul_one]
  apply le_trans _ (add_le_add_left base _)
  rw [← sub_le_iff_le_add', guessProbability, ← Finset.sum_sub_distrib,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ a), sub_self, zero_add]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (M.measure_abs_sub_le (ρ x) (ρ a) x)) (p x).2.1

/-- A bound on the radius about a most probable state controls the advantage
over the best constant guess. No comparison between two alternatives is needed. -/
lemma guessProbability_le (M : POVM X d) (p : ProbDistribution X) (ρ : X → MState d)
    (a : X) (ha : ∀ x, (p x : ℝ) ≤ (p a : ℝ)) {δ : ℝ}
    (hδ : ∀ x, x ≠ a → TrDistance (ρ x) (ρ a) ≤ δ) :
    M.guessProbability p ρ ≤ (p a : ℝ) + (1 - (p a : ℝ)) * δ := by
  classical
  apply (M.guessProbability_le_weighted p ρ a ha).trans
  rw [← sum_erase_prior p a, Finset.sum_mul]
  exact add_le_add le_rfl (Finset.sum_le_sum fun x hx ↦
    mul_le_mul_of_nonneg_left (hδ x (Finset.mem_erase.mp hx).1) (p x).2.1)

/-- Inverting the bound gives an explicit witness. A nondegenerate prior
guarantees at least one alternative to the most probable label. -/
lemma exists_separated_of_guess (M : POVM X d) (p : ProbDistribution X) (ρ : X → MState d)
    (a : X) (ha : ∀ x, (p x : ℝ) ≤ (p a : ℝ)) (hp : (p a : ℝ) < 1) :
    ∃ x, x ≠ a ∧ (M.guessProbability p ρ - (p a : ℝ)) / (1 - (p a : ℝ)) ≤
      TrDistance (ρ x) (ρ a) := by
  classical
  have ne : (Finset.univ.erase a).Nonempty := by
    by_contra h
    have hz := sum_erase_prior p a
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hz
    exact (sub_pos.mpr hp).ne hz
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image (Finset.univ.erase a)
    (fun z ↦ TrDistance (ρ z) (ρ a)) ne
  refine ⟨x, (Finset.mem_erase.mp hx).1, ?_⟩
  rw [div_le_iff₀ (sub_pos.mpr hp), sub_le_iff_le_add', mul_comm]
  exact M.guessProbability_le p ρ a ha fun z hz ↦
    hmax z (Finset.mem_erase.mpr ⟨hz, Finset.mem_univ z⟩)

end POVM

end
