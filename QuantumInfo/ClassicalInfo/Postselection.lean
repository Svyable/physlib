/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.ClassicalInfo.Distribution
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Retained-trial guessing probabilities

## i. Overview

For a uniformly sampled target and an independent guess with distribution
`p`, a reporting probability may depend on both labels. The common uniform
target factor cancels from the retained correctness fraction. The following
bound prices selective retention using the native finite probability types.

## ii. Key results

- `ProbDistribution.retained_sub_scaled_hits`: exact excess retention.
- `ProbDistribution.retained_hit_fraction_le`: bound on conditional correctness.
- `ProbDistribution.retained_hit_fraction_eq`: attainment at equal miss ratios.

## iii. Table of contents

- A. Retained weights and conditional correctness

## iv. References

The calculation uses finite sums and elementary conditioning on a
positive-probability retention event.
-/

@[expose] public section

open scoped BigOperators

namespace ProbDistribution

variable {X : Type*} [Fintype X]

/-! ## A. Retained weights and conditional correctness -/

/-- Retained mass before dividing by the uniformly sampled target count. -/
noncomputable def retainedWeight (p : ProbDistribution X) (keep : X → X → Prob) : ℝ :=
  ∑ x, ∑ y, (p y : ℝ) * (keep x y : ℝ)

/-- Retained correct mass on the same scale as the total retained mass. -/
noncomputable def retainedHits (p : ProbDistribution X) (keep : X → X → Prob) : ℝ :=
  ∑ y, (p y : ℝ) * (keep y y : ℝ)

/-- Exact excess over a reference in which each miss is retained at fraction r
of the correct-guess retention for the same guess. -/
lemma retained_sub_scaled_hits [DecidableEq X] (p : ProbDistribution X)
    (keep : X → X → Prob) (r : ℝ) :
    p.retainedWeight keep - (1 + (Fintype.card X - 1 : ℝ) * r) * p.retainedHits keep =
      ∑ y, ∑ x ∈ Finset.univ.erase y, (p y : ℝ) * ((keep x y : ℝ) - r * (keep y y : ℝ)) := by
  unfold retainedWeight retainedHits
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
  have : Nonempty X := ⟨y⟩
  rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  ring

/-- Lower bounds on the relative retention of misses give an upper bound
on correctness conditional on positive retention. -/
lemma retained_hit_fraction_le (p : ProbDistribution X) (keep : X → X → Prob) (r : ℝ)
    (hk : ∀ x y, x ≠ y → r * (keep y y : ℝ) ≤ (keep x y : ℝ))
    (ht : 0 < p.retainedWeight keep) (hr : 0 < 1 + (Fintype.card X - 1 : ℝ) * r) :
    p.retainedHits keep / p.retainedWeight keep ≤ 1 / (1 + (Fintype.card X - 1 : ℝ) * r) := by
  classical
  rw [div_le_div_iff₀ ht hr, one_mul, mul_comm, ← sub_nonneg,
    retained_sub_scaled_hits]
  exact Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun x hx ↦
    mul_nonneg Prob.zero_le_coe (sub_nonneg.mpr (hk x y (Finset.mem_erase.mp hx).1))

/-- The bound is attained when every miss has exactly the reference retention ratio. -/
lemma retained_hit_fraction_eq (p : ProbDistribution X) (keep : X → X → Prob) (r : ℝ)
    (hk : ∀ x y, x ≠ y → (keep x y : ℝ) = r * (keep y y : ℝ))
    (ht : 0 < p.retainedWeight keep) (hr : 0 < 1 + (Fintype.card X - 1 : ℝ) * r) :
    p.retainedHits keep / p.retainedWeight keep = 1 / (1 + (Fintype.card X - 1 : ℝ) * r) := by
  classical
  rw [div_eq_div_iff ht.ne' hr.ne', one_mul, mul_comm, eq_comm,
    ← sub_eq_zero, retained_sub_scaled_hits]
  refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun x hx ↦ ?_
  rw [hk x y (Finset.mem_erase.mp hx).1, sub_self, mul_zero]

end ProbDistribution
