/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Postselection in remote guessing experiments

Selective reporting can change the observed hit rate under no-signalling.

## i. Overview

Each target is equally likely. The distribution `p` of guesses is the same for each
target, as for the receiver in a no-signalling experiment. The probability `keep x y`
of reporting a trial can depend on both the target `x` and the guess `y`. These
weights need no normalization in the ratio of retained hits to all retained trials.

## ii. Key results

* `RemoteGuessing.hit_fraction_le` bounds the reported hit fraction.
* `RemoteGuessing.hit_fraction_eq` gives a sufficient condition for equality.
* `RemoteGuessing.four_choice_half` gives a four-target example with twice the chance rate.

## iii. Table of contents

- A. Retained weights
- B. Bounds and equality

## iv. References

The calculation uses finite sums and conditioning on retention.
-/

@[expose] public section

noncomputable section

namespace RemoteGuessing

variable {X : Type*} [Fintype X]

/-! ## A. Retained weights -/

/-- Total weight of retained trials, summed over equally likely targets.
The first argument of `keep` is the target and the second is the guess. -/
def retained (p : X → ℝ) (keep : X → X → ℝ) : ℝ :=
  ∑ x, ∑ y, p y * keep x y

/-- Weight of retained correct guesses on the same scale as `retained`. -/
def hits (p : X → ℝ) (keep : X → X → ℝ) : ℝ :=
  ∑ y, p y * keep y y

/-- Exact decomposition of the selection bias relative to a benchmark in which
each miss is retained at a fraction `r` of the hit rate for the same guess. -/
lemma retained_sub_scaled_hits [DecidableEq X] (p : X → ℝ) (keep : X → X → ℝ) (r : ℝ) :
    retained p keep - (1 + (Fintype.card X - 1 : ℝ) * r) * hits p keep =
      ∑ y, ∑ x ∈ Finset.univ.erase y, p y * (keep x y - r * keep y y) := by
  unfold retained hits
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
  have : Nonempty X := ⟨y⟩
  rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  ring

/-! ## B. Bounds and equality -/

/-- With positive retention, a lower bound on the relative retention of each miss
gives a sharp upper bound on the reported fraction of correct guesses. -/
lemma hit_fraction_le (p : X → ℝ) (keep : X → X → ℝ) (r : ℝ)
    (hp : ∀ y, 0 ≤ p y) (hk : ∀ x y, x ≠ y → r * keep y y ≤ keep x y)
    (ht : 0 < retained p keep) (hr : 0 < 1 + (Fintype.card X - 1 : ℝ) * r) :
    hits p keep / retained p keep ≤ 1 / (1 + (Fintype.card X - 1 : ℝ) * r) := by
  classical
  rw [div_le_div_iff₀ ht hr, one_mul, mul_comm, ← sub_nonneg,
    retained_sub_scaled_hits]
  exact Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun x hx ↦
    mul_nonneg (hp y) (sub_nonneg.mpr (hk x y (Finset.mem_erase.mp hx).1))

/-- If every miss is retained at exactly the benchmark fraction, the bound is attained. -/
lemma hit_fraction_eq (p : X → ℝ) (keep : X → X → ℝ) (r : ℝ)
    (hk : ∀ x y, x ≠ y → keep x y = r * keep y y)
    (ht : 0 < retained p keep) (hr : 0 < 1 + (Fintype.card X - 1 : ℝ) * r) :
    hits p keep / retained p keep = 1 / (1 + (Fintype.card X - 1 : ℝ) * r) := by
  classical
  rw [div_eq_div_iff ht.ne' hr.ne', one_mul, mul_comm, eq_comm,
    ← sub_eq_zero, retained_sub_scaled_hits]
  refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun x hx ↦ ?_
  rw [hk x y (Finset.mem_erase.mp hx).1, sub_self, mul_zero]

/-- For four equiprobable targets, keeping all hits and one third of misses
gives a reported hit fraction of one half for every normalized guess distribution. -/
lemma four_choice_half (p : Fin 4 → ℝ) (hp : ∑ y, p y = 1) :
    let keep : Fin 4 → Fin 4 → ℝ := fun x y ↦ if x = y then 1 else 1 / 3
    hits p keep / retained p keep = 1 / 2 := by
  intro keep
  have h : hits p keep = 1 := by simp [hits, keep, hp]
  have t := retained_sub_scaled_hits p keep (1 / 3)
  have zero : ∀ y, (∑ x ∈ Finset.univ.erase y,
      p y * (keep x y - 1 / 3 * keep y y)) = 0 := by
    intro y
    exact Finset.sum_eq_zero fun x hx ↦ by simp [keep, (Finset.mem_erase.mp hx).1]
  rw [h, show retained p keep = 2 from by
    simp only [zero, Finset.sum_const_zero, sub_eq_zero, h] at t
    rw [t]
    norm_num]

end RemoteGuessing

end
