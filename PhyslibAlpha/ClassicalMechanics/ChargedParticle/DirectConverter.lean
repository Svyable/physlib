/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Direct conversion of ion energy

A finite test determines whether a single retarding voltage can yield positive net power.

## i. Overview

Each incident ion group carries current `I i` and longitudinal kinetic energy per unit
positive charge `U i`. A collector at voltage `V` accepts groups with `V < U i`. Equality
is excluded because zero residual energy alone does not establish arrival. For accepted
groups the recovered electrical power is current times voltage. Rejected groups retain
their incident energy. The model omits secondary emission, space charge and grid losses.

For each stopping voltage, compute the power using all groups at or above that voltage.
This gives a limiting value as the bias approaches the threshold from below. It need
not be attainable. A fixed operating load can be exceeded precisely when one of these
finitely many limiting values exceeds it. The load is independent of voltage.

## ii. Key results

- `power_balance` separates recovered, residual and rejected power.
- `exists_positive_net_iff` reduces a continuous voltage search to the incident spectrum.

## iii. Table of contents

- A. Power balance
- B. A finite test for positive net power

## iv. References

* W. L. Barr and R. W. Moir, Test Results on Plasma Direct Converters,
  [1983](https://doi.org/10.13182/FST83-A20820). The experiments motivate the model.
  [ref: barr_moir_1983]
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.DirectConverter

open Finset

variable {ι : Type*} [Fintype ι] (U I : ι → ℝ)

/-!

## A. Power balance

-/

/-- Electrical power recovered at the retarding voltage V. -/
def power (V : ℝ) : ℝ := V * ∑ i, if V < U i then I i else 0

/-- Longitudinal kinetic power left in accepted particles. -/
def residual (V : ℝ) : ℝ := ∑ i, if V < U i then (U i - V) * I i else 0

/-- Longitudinal kinetic power in groups that fail the strict transmission test. -/
def rejected (V : ℝ) : ℝ := ∑ i, if V < U i then 0 else U i * I i

/-- Only part of the incident longitudinal kinetic power becomes electrical power. -/
lemma power_balance (V : ℝ) :
    power U I V + residual U I V + rejected U I V = ∑ i, U i * I i := by
  unfold power residual rejected
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : V < U i
  · simp only [ite_eq_left h]
    ring
  · simp [h]

lemma power_le_incident (hU : ∀ i, 0 ≤ U i) (hI : ∀ i, 0 ≤ I i) (V : ℝ) :
    power U I V ≤ ∑ i, U i * I i := by
  unfold power
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  split
  · exact mul_le_mul_of_nonneg_right (by assumption : V < U i).le (hI i)
  · rw [mul_zero]
    exact mul_nonneg (hU i) (hI i)

/-!

## B. A finite test for positive net power

-/

/-- Current present just below a stopping voltage, including groups tied there. -/
def tailCurrent (u : ℝ) : ℝ := ∑ i, if u ≤ U i then I i else 0

lemma tailCurrent_nonneg (hI : ∀ i, 0 ≤ I i) (u : ℝ) : 0 ≤ tailCurrent U I u :=
  sum_nonneg fun i _ => by split <;> simp [hI]

/-- The least stopping voltage above a successful bias gives a strictly better
limiting power, even when several groups share that stopping voltage. -/
lemma exists_threshold_of_pos {V : ℝ} (hV : 0 ≤ V) (hp : 0 < power U I V) :
    ∃ i, power U I V < U i * tailCurrent U I (U i) := by
  have hex : ∃ i, V < U i := by
    by_contra! h
    simp [power, fun i => not_lt.mpr (h i)] at hp
  obtain ⟨j, hj⟩ := hex
  obtain ⟨i, hi, hmin⟩ := exists_min_image (univ.filter fun k => V < U k) U
    ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  have hvi := (mem_filter.mp hi).2
  have he : power U I V = V * tailCurrent U I (U i) := by
    have hiff (k : ι) : V < U k ↔ U i ≤ U k :=
      ⟨fun h => hmin k (mem_filter.mpr ⟨mem_univ _, h⟩), fun h => hvi.trans_le h⟩
    simp only [power, tailCurrent, hiff]
  rw [he] at hp ⊢
  exact ⟨i, mul_lt_mul_of_pos_right hvi (pos_of_mul_pos_right hp hV)⟩

/-- A fixed load can be exceeded exactly when some limiting power exceeds it.
The reverse implication chooses a bias strictly below that threshold. -/
lemma exists_positive_net_iff (hI : ∀ i, 0 ≤ I i) {L : ℝ} (hL : 0 ≤ L) :
    (∃ V : ℝ, 0 ≤ V ∧ 0 < power U I V - L) ↔
    ∃ i, L < U i * tailCurrent U I (U i) := by
  constructor
  · rintro ⟨V, hV, hp⟩
    obtain ⟨i, hi⟩ := exists_threshold_of_pos U I hV (hL.trans_lt (sub_pos.mp hp))
    exact ⟨i, (sub_pos.mp hp).trans hi⟩
  rintro ⟨i, hi⟩
  have hu := pos_of_mul_pos_left (hL.trans_lt hi) (tailCurrent_nonneg U I hI _)
  have ht := pos_of_mul_pos_right (hL.trans_lt hi) hu.le
  obtain ⟨V, hlow, hhigh⟩ := exists_between ((div_lt_iff₀ ht).mpr hi)
  have hV := (div_nonneg hL ht.le).trans hlow.le
  refine ⟨V, hV, sub_pos.mpr (((div_lt_iff₀ ht).mp hlow).trans_le ?_)⟩
  apply mul_le_mul_of_nonneg_left _ hV
  refine sum_le_sum fun j _ => ?_
  by_cases h : U i ≤ U j
  · simp [h, hhigh.trans_le h]
  · simp only [ite_eq_right h]
    split <;> simp [hI]

/-- Positive electrical output is strictly less than the incident longitudinal power
because every accepted group must retain some kinetic energy. -/
lemma power_lt_incident_of_pos (hU : ∀ i, 0 ≤ U i) (hI : ∀ i, 0 ≤ I i)
    {V : ℝ} (hV : 0 ≤ V) (hp : 0 < power U I V) :
    power U I V < ∑ i, U i * I i := by
  obtain ⟨i, hi⟩ := exists_threshold_of_pos U I hV hp
  apply hi.trans_le
  unfold tailCurrent
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  split
  · exact mul_le_mul_of_nonneg_right (by assumption) (hI j)
  · rw [mul_zero]
    exact mul_nonneg (hU j) (hI j)

end ClassicalMechanics.DirectConverter
