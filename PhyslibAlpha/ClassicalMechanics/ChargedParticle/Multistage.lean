/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.DirectConverter
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!

# Optimal voltage sets for a multistage ion collector

A finite search over stopping voltages solves the ideal collector placement problem.

## i. Overview

An ideal separator routes each ion group to the highest eligible voltage in a finite
set. A group may bypass all stages for zero recovery. It contributes current at most
once. The model ignores interception and space charge. The stage count is an upper
bound, so unused and duplicate voltages need no additional representation.

For a required positive voltage clearance, subtract that clearance from each stopping
voltage and allow equality at the reduced threshold. Rounding each installed voltage
up to the next eligible threshold preserves every group that used it. Thus there is
an actual optimum among finitely many sets. For strict transmission without a specified
clearance, rounding instead gives a strict improvement in the relaxed problem whenever
the output is positive.

## ii. Key results

- `optimal_layout` gives an optimal finite set for the inclusive rule.
- `strictPower_lt_capacity` excludes attainment at positive output under the strict rule.
- `strictPower_singleton` recovers the single collector model.

## iii. Table of contents

- A. Routing
- B. Finite optimization
- C. Strict transmission

## iv. References

* W. L. Barr and R. W. Moir, Test Results on Plasma Direct Converters. [ref: barr_moir_1983]
  The routing assumption here idealizes the physical separation of ion groups.
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.DirectConverter

open Finset

/-!

## A. Routing

-/

/-- Highest accepted bias, with zero as the bypass option. -/
def bias (s : Finset ℝ) (p : ℝ → Prop) [DecidablePred p] : ℝ :=
  (insert 0 (s.filter p)).max' (by simp)

variable (s : Finset ℝ) (p : ℝ → Prop) [DecidablePred p]

lemma bias_nonneg : 0 ≤ bias s p :=
  le_max' _ _ (mem_insert_self _ _)

lemma le_bias {v : ℝ} (hv : v ∈ s) (hp : p v) : v ≤ bias s p :=
  le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ⟨hv, hp⟩))

lemma bias_spec (h : 0 < bias s p) : bias s p ∈ s ∧ p (bias s p) := by
  have hm : bias s p ∈ insert 0 (s.filter p) := max'_mem _ _
  exact mem_filter.mp ((mem_insert.mp hm).resolve_left h.ne')

variable {ι : Type*} [Fintype ι] (U I : ι → ℝ)

/-- Power with inclusive thresholds. A prescribed clearance can be absorbed into U. -/
def layoutPower (s : Finset ℝ) : ℝ := ∑ i, bias s (· ≤ U i) * I i

/-- Power when a group must retain strictly positive longitudinal energy. -/
def strictPower (s : Finset ℝ) : ℝ := ∑ i, bias s (· < U i) * I i

lemma strictPower_singleton {v : ℝ} (hv : 0 ≤ v) :
    strictPower U I {v} = power U I v := by
  unfold strictPower power
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hb := bias_nonneg {v} (· < U i)
  by_cases h : v < U i
  · rw [ite_eq_left h]
    congr 1
    apply le_antisymm _ (le_bias _ _ (mem_singleton_self v) h)
    rcases hb.eq_or_lt with hz | hp
    · exact hz.symm.le.trans hv
    · exact (mem_singleton.mp (bias_spec _ _ hp).1).le
  · have hz : bias {v} (· < U i) = 0 := by
      by_contra hn
      obtain ⟨hm, hl⟩ := bias_spec _ _ (lt_of_le_of_ne hb (Ne.symm hn))
      exact h ((mem_singleton.mp hm) ▸ hl)
    rw [ite_eq_right h, hz, zero_mul, mul_zero]

/-!

## B. Finite optimization

-/

/-- Distinct positive stopping voltages. -/
def levels : Finset ℝ := (univ.image U).filter (0 < ·)

/-- Candidate voltage sets using at most k collectors. -/
def layouts (k : ℕ) : Finset (Finset ℝ) := (levels U).powerset.filter (fun s => s.card ≤ k)

lemma mem_layouts {k : ℕ} : s ∈ layouts U k ↔ s ⊆ levels U ∧ s.card ≤ k := by
  simp [layouts]

lemma layouts_nonempty (k : ℕ) : (layouts U k).Nonempty :=
  ⟨∅, by simp [mem_layouts]⟩

/-- Maximum inclusive output over the finite search. -/
def capacity (k : ℕ) : ℝ := (layouts U k).sup' (layouts_nonempty U k) (layoutPower U I)

lemma capacity_attained (k : ℕ) :
    ∃ t ∈ layouts U k, capacity U I k = layoutPower U I t :=
  exists_mem_eq_sup' (layouts_nonempty U k) _

lemma layout_le_capacity {k : ℕ} (hs : s ∈ layouts U k) :
    layoutPower U I s ≤ capacity U I k :=
  le_sup' (layoutPower U I) hs

/-- Move a stage up to the least positive threshold satisfying the routing rule.
A stage with no such threshold drops out. -/
def raiseStage (R : ℝ → ℝ → Prop) [DecidableRel R] (v : ℝ) : ℝ :=
  let a := (levels U).filter (R v)
  if h : a.Nonempty then a.min' h else 0

variable (R : ℝ → ℝ → Prop) [DecidableRel R]

/-- Repeated raised voltages coalesce, so rounding never needs extra collectors. -/
def rounded : Finset ℝ := s.image (raiseStage U R) ∩ levels U

lemma rounded_mem {k : ℕ} (hs : s.card ≤ k) : rounded s U R ∈ layouts U k :=
  (mem_layouts _ _).mpr ⟨inter_subset_right,
    (card_le_card inter_subset_left).trans (card_image_le.trans hs)⟩

lemma raised_bias (i : ι) (hi : 0 < U i) {v : ℝ} (hv : v ∈ s) (hr : R v (U i)) :
    ∃ w, R v w ∧ w ≤ bias (rounded s U R) (· ≤ U i) := by
  let a := (levels U).filter (R v)
  have ha : U i ∈ a := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem U (mem_univ i), hi⟩, hr⟩
  have hn : a.Nonempty := ⟨_, ha⟩
  obtain ⟨hm, hw⟩ := mem_filter.mp (a.min'_mem hn)
  have he : raiseStage U R v = a.min' hn := dite_eq_left hn
  exact ⟨_, hw, le_bias _ _ (mem_inter.mpr ⟨mem_image.mpr ⟨v, hv, he⟩, hm⟩) (min'_le a _ ha)⟩

lemma layoutPower_le_capacity (hI : ∀ i, 0 ≤ I i) {k : ℕ} (hs : s.card ≤ k) :
    layoutPower U I s ≤ capacity U I k := by
  refine le_trans ?_ (layout_le_capacity _ U I (rounded_mem s U (· ≤ ·) hs))
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hI i)
  rcases (bias_nonneg s (· ≤ U i)).eq_or_lt with hz | hp
  · exact hz.symm.le.trans (bias_nonneg _ _)
  obtain ⟨hm, hl⟩ := bias_spec _ _ hp
  obtain ⟨_, h, hw⟩ := raised_bias s U (· ≤ ·) i (hp.trans_le hl) hm hl
  exact le_trans h hw

/-- Optimal placement for arbitrary real thresholds, including thresholds reduced
by a fixed positive clearance. No sign assumption on the thresholds is required. -/
lemma optimal_layout (hI : ∀ i, 0 ≤ I i) (k : ℕ) :
    ∃ t ∈ layouts U k, ∀ s : Finset ℝ, s.card ≤ k → layoutPower U I s ≤ layoutPower U I t := by
  obtain ⟨t, ht, he⟩ := capacity_attained U I k
  exact ⟨t, ht, fun s hs => (layoutPower_le_capacity s U I hI hs).trans_eq he⟩

/-!

## C. Strict transmission

-/

lemma strictPower_nonneg (hI : ∀ i, 0 ≤ I i) : 0 ≤ strictPower U I s :=
  sum_nonneg fun i _ => mul_nonneg (bias_nonneg _ _) (hI i)

/-- Positive strict output always falls short of the finite inclusive optimum. -/
lemma strictPower_lt_capacity (hI : ∀ i, 0 ≤ I i) {k : ℕ} (hs : s.card ≤ k)
    (hp : 0 < strictPower U I s) : strictPower U I s < capacity U I k := by
  refine lt_of_lt_of_le ?_ (layout_le_capacity _ U I (rounded_mem s U (· < ·) hs))
  have hlt (i : ι) (hi : 0 < bias s (· < U i)) :
      bias s (· < U i) < bias (rounded s U (· < ·)) (· ≤ U i) := by
    obtain ⟨hm, hl⟩ := bias_spec _ _ hi
    obtain ⟨_, h, hw⟩ := raised_bias s U (· < ·) i (hi.trans hl) hm hl
    exact lt_of_lt_of_le h hw
  apply sum_lt_sum
  · intro i _
    apply mul_le_mul_of_nonneg_right _ (hI i)
    rcases (bias_nonneg s (· < U i)).eq_or_lt with hz | hi
    · exact hz.symm.le.trans (bias_nonneg _ _)
    · exact (hlt i hi).le
  · by_contra! h
    apply hp.not_ge
    refine sum_nonpos fun i hi => ?_
    by_contra! hpos
    exact (h i hi).not_gt (mul_lt_mul_of_pos_right
      (hlt i (pos_of_mul_pos_left hpos (hI i))) (pos_of_mul_pos_right hpos (bias_nonneg _ _)))

end ClassicalMechanics.DirectConverter
