/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringNoiseCertificate

/-!
# Separating sign defects from correlation errors

Charge missed corners and inaccurate correlations to disjoint parts of the steering witness.

## i. Overview

Each of the two longer axes gives an estimate for two pair moments.
The remaining sign defect controls the mass of any missing corner.
Using both estimates for the first pair balances the squared errors between
these axes. The third component never needs to be divided by a small visibility.

## ii. Key results

- `Steering.split_loss` separates the sign and displacement costs.
- `Steering.off_diagonal_gap` forces the six mixed sign patterns.
- `Steering.diagonal_gap` supplies an additional pattern at higher visibility.

## iii. Table of contents

- A. Splitting the cost
- B. Pair estimates
- C. Moment gaps

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

variable {I : Type} [Fintype I] {p r s t x y z : I → ℝ} {v : ℝ}

/-! ## A. Splitting the cost -/

/-- Part of the per-label loss paid by nondeterministic responses. -/
def signDefect (a b c : ℝ) : ℝ := 4 * (1 - a ^ 2) + 4 * (1 - b ^ 2) + (1 - c ^ 2)

/-- Total weighted defect of all response signs. -/
def defectCost (p r s t : I → ℝ) : ℝ := ∑ i, p i * signDefect (r i) (s i) (t i)

/-- Squared displacement between biases and normalized Bloch components. -/
def displacement (p r x : I → ℝ) : ℝ := ∑ i, p i * (r i - x i) ^ 2

lemma split_loss (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (he : ∀ i, 4 * x i ^ 2 + 4 * y i ^ 2 + z i ^ 2 ≤ 9)
    (hr : pairMean p r x = v) (hs : pairMean p s y = v) (ht : pairMean p t z = v) :
    defectCost p r s t + 4 * displacement p r x + 4 * displacement p s y ≤ 18 * (1 - v) := by
  rw [← loss_sum hn hr hs ht]
  simp only [defectCost, displacement, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [mul_left_comm (4 : ℝ) (p i), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hp i)
  unfold signDefect signLoss
  linarith [he i, sq_nonneg (z i - t i)]

/-! ## B. Pair estimates -/

lemma displaced_pair (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1) (hs : ∀ i, s i ^ 2 ≤ 1)
    (he : pairMean p s x = -v / 4) :
    -v / 4 - (32/3 * displacement p r x + 3/128) ≤ pairMean p r s ∧
      pairMean p r s ≤ -v / 4 + (4 * displacement p r x + 1/16) := by
  have h1 : pairMean p s x ≤ pairMean p r s +
      (32/3 * displacement p r x + 3/128 * (∑ i, p i)) := by
    simp only [pairMean, displacement, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_left_comm (32/3 : ℝ) (p i), mul_comm (3/128 : ℝ), ← mul_add, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hp i)
    linarith [hs i, sq_nonneg (64 * (r i - x i) + 3 * s i)]
  have h2 : pairMean p r s ≤ pairMean p s x +
      (4 * displacement p r x + 1/16 * (∑ i, p i)) := by
    simp only [pairMean, displacement, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_left_comm (4 : ℝ) (p i), mul_comm (1/16 : ℝ), ← mul_add, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hp i)
    linarith [hs i, sq_nonneg (8 * (r i - x i) - s i)]
  rw [hn, he] at h1 h2
  constructor <;> linarith

/-- The two long axes provide overlapping estimates of the three pair moments. -/
structure PairBudget (a b c d u w v : ℝ) : Prop where
  nonnegU : 0 ≤ u
  nonnegW : 0 ≤ w
  budget : d + 4*u + 4*w ≤ 18 * (1 - v)
  first : -v/4 - (32/3*u + 3/128) ≤ a ∧ a ≤ -v/4 + (4*u + 1/16)
  second : -v/4 - (32/3*u + 3/128) ≤ b ∧ b ≤ -v/4 + (4*u + 1/16)
  reverse : -v/4 - (32/3*w + 3/128) ≤ a ∧ a ≤ -v/4 + (4*w + 1/16)
  third : -v/4 - (32/3*w + 3/128) ≤ c ∧ c ≤ -v/4 + (4*w + 1/16)

lemma pair_budget (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (hb : ∀ i, r i ^ 2 ≤ 1 ∧ s i ^ 2 ≤ 1 ∧ t i ^ 2 ≤ 1)
    (he : ∀ i, 4 * x i ^ 2 + 4 * y i ^ 2 + z i ^ 2 ≤ 9)
    (hr : pairMean p r x = v) (hs : pairMean p s y = v) (ht : pairMean p t z = v)
    (hsx : pairMean p s x = -v/4) (htx : pairMean p t x = -v/4)
    (hry : pairMean p r y = -v/4) (hty : pairMean p t y = -v/4) :
    PairBudget (pairMean p r s) (pairMean p r t) (pairMean p s t)
      (defectCost p r s t) (displacement p r x) (displacement p s y) v := by
  have eq : pairMean p r s = pairMean p s r :=
    Finset.sum_congr rfl fun i _ => by rw [mul_comm (r i)]
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _),
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _),
    split_loss hp hn he hr hs ht, displaced_pair hp hn (fun i => (hb i).2.1) hsx,
    displaced_pair hp hn (fun i => (hb i).2.2) htx, ?_,
    displaced_pair hp hn (fun i => (hb i).2.2) hty⟩
  rw [eq]
  exact displaced_pair hp hn (fun i => (hb i).1) hry

/-! ## C. Moment gaps -/

variable {a b c d u w : ℝ}

lemma off_diagonal_gap (h : PairBudget a b c d u w v) (hv : 99/100 ≤ v) :
    a + b + 2*d < 0 ∧ a + c + 2*d < 0 ∧ b + c + 2*d < 0 := by
  obtain ⟨_, _, _, _, _, _, _⟩ := h
  constructor
  · linarith
  · constructor <;> linarith

lemma diagonal_gap (h : PairBudget a b c d u w v) (hv : 399/400 ≤ v) :
    4*d < 1 + a + b + c := by
  linarith only [hv, h.budget, h.first.1, h.second.1, h.reverse.1, h.third.1]

end Steering
