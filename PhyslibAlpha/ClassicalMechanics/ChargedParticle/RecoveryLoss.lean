/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.Multistage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Sharp recovery loss in a multistage direct converter

Distinct positive stopping voltages carrying positive current determine the saturation count.

## i. Overview

A common factor strictly below one converts a limiting voltage set into a physical
strict layout while retaining at least that fraction of its output. Hence the inclusive
capacity is the exact supremum for strict transmission. The difference between incident
power and capacity is the greatest lower bound on unrecovered power.

An omitted active voltage creates a strictly positive loss. Adding it improves one
group without reducing any other contribution. The stage count needed for arbitrarily
small loss therefore counts distinct active voltages, ignoring ties and zero currents.

## ii. Key results

- `strictPower_isLUB` and `loss_isGLB` give the two sharp bounds.
- `zero_loss_iff` characterizes saturation for every finite incident spectrum.
- `capacity_lt_succ` proves strict improvement before saturation.

## iii. Table of contents

- A. Approaching capacity
- B. Recovery losses
- C. The saturation count

## iv. References

* W. L. Barr and R. W. Moir, Test Results on Plasma Direct Converters. [ref: barr_moir_1983]
  The results below concern the ideal routing model in `Multistage`.
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.DirectConverter

open Finset

variable {ι : Type*} [Fintype ι] (U I : ι → ℝ) (k : ℕ)

/-!

## A. Approaching capacity

-/

lemma capacity_nonneg (hI : ∀ i, 0 ≤ I i) : 0 ≤ capacity U I k := by
  obtain ⟨t, _, he⟩ := capacity_attained U I k
  rw [he]
  exact sum_nonneg fun i _ => mul_nonneg (bias_nonneg _ _) (hI i)

lemma strictPower_le_capacity (hI : ∀ i, 0 ≤ I i) {s : Finset ℝ} (hs : s.card ≤ k) :
    strictPower U I s ≤ capacity U I k := by
  rcases (strictPower_nonneg s U I hI).eq_or_lt with h | h
  · exact h.symm.le.trans (capacity_nonneg U I k hI)
  · exact (strictPower_lt_capacity s U I hI hs h).le

/-- Multiplying all voltages by r below one makes each previously productive
assignment strictly feasible. Rerouting can only add to the guaranteed output. -/
lemma scale_layout (s : Finset ℝ) (hI : ∀ i, 0 ≤ I i) {r : ℝ} (hr : r < 1) :
    r * layoutPower U I s ≤ strictPower U I (s.image (r * ·)) := by
  unfold layoutPower strictPower
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hI i)
  rcases (bias_nonneg s (· ≤ U i)).eq_or_lt with hz | hp
  · rw [← hz, mul_zero]
    exact bias_nonneg _ _
  obtain ⟨hm, hl⟩ := bias_spec _ _ hp
  exact le_bias _ _ (mem_image_of_mem (r * ·) hm)
    ((mul_lt_of_lt_one_left hp hr).trans_le hl)

/-- Every target strictly below capacity is exceeded by a strict layout. -/
lemma exists_strict_above (hI : ∀ i, 0 ≤ I i) {L : ℝ} (h : L < capacity U I k) :
    ∃ s : Finset ℝ, s.card ≤ k ∧ L < strictPower U I s := by
  by_cases hL : L < 0
  · exact ⟨∅, by simp, hL.trans_le (strictPower_nonneg _ U I hI)⟩
  have hc := (not_lt.mp hL).trans_lt h
  obtain ⟨r, hl, hr⟩ := exists_between ((div_lt_one hc).mpr h)
  obtain ⟨t, ht, he⟩ := capacity_attained U I k
  refine ⟨t.image (r * ·), card_image_le.trans ((mem_layouts t U).mp ht).2, ?_⟩
  have hlt := (div_lt_iff₀ hc).mp hl
  rw [he] at hlt
  exact hlt.trans_le (scale_layout U I t hI hr)

lemma strictPower_isLUB (hI : ∀ i, 0 ≤ I i) :
    IsLUB {P | ∃ s : Finset ℝ, s.card ≤ k ∧ P = strictPower U I s} (capacity U I k) := by
  constructor
  · rintro _ ⟨s, hs, rfl⟩
    exact strictPower_le_capacity U I k hI hs
  · intro b hb
    by_contra! h
    obtain ⟨s, hs, hp⟩ := exists_strict_above U I k hI h
    exact hp.not_ge (hb ⟨s, hs, rfl⟩)

/-!

## B. Recovery losses

-/

/-- The sharp loss includes both rejected groups and residual longitudinal energy. -/
lemma loss_isGLB (hI : ∀ i, 0 ≤ I i) :
    IsGLB {L | ∃ s : Finset ℝ, s.card ≤ k ∧ L = (∑ i, U i * I i) - strictPower U I s}
      ((∑ i, U i * I i) - capacity U I k) := by
  constructor
  · rintro _ ⟨s, hs, rfl⟩
    exact sub_le_sub_left (strictPower_le_capacity U I k hI hs) _
  · intro b hb
    by_contra! h
    obtain ⟨s, hs, hp⟩ := exists_strict_above U I k hI
      (show (∑ i, U i * I i) - b < capacity U I k by linarith)
    exact (show (∑ i, U i * I i) - strictPower U I s < b by linarith).not_ge
      (hb ⟨s, hs, rfl⟩)

/-- Distinct positive stopping voltages with nonzero physical current. -/
def activeLevels : Finset ℝ := (univ.filter fun i => 0 < U i ∧ 0 < I i).image U

lemma bias_le_stop (s : Finset ℝ) {u : ℝ} (hu : 0 ≤ u) : bias s (· ≤ u) ≤ u := by
  rcases (bias_nonneg s (· ≤ u)).eq_or_lt with h | h
  · exact h.symm.le.trans hu
  · exact (bias_spec _ _ h).2

lemma layout_le_incident (hU : ∀ i, 0 ≤ U i) (hI : ∀ i, 0 ≤ I i) (s : Finset ℝ) :
    layoutPower U I s ≤ ∑ i, U i * I i :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (bias_le_stop s (hU i)) (hI i)

/-- A layout recovers all power under the inclusive rule precisely when it includes
every active threshold. -/
lemma layout_eq_incident_iff (hU : ∀ i, 0 ≤ U i) (hI : ∀ i, 0 ≤ I i) (s : Finset ℝ) :
    layoutPower U I s = ∑ i, U i * I i ↔ activeLevels U I ⊆ s := by
  unfold layoutPower activeLevels
  rw [sum_eq_sum_iff_of_le (fun i _ =>
    mul_le_mul_of_nonneg_right (bias_le_stop s (hU i)) (hI i)), image_subset_iff]
  constructor
  · intro h i hi
    obtain ⟨hu, hc⟩ := (mem_filter.mp hi).2
    have he := mul_right_cancel₀ hc.ne' (h i (mem_univ _))
    exact he ▸ (bias_spec s (· ≤ U i) (hu.trans_eq he.symm)).1
  · intro h i hi
    rcases (hI i).eq_or_lt with hz | hc
    · rw [← hz, mul_zero, mul_zero]
    apply congrArg (· * I i)
    refine le_antisymm (bias_le_stop s (hU i)) ?_
    rcases (hU i).eq_or_lt with hz | hu
    · exact hz.symm.le.trans (bias_nonneg _ _)
    · exact le_bias _ _ (h i (mem_filter.mpr ⟨hi, hu, hc⟩)) le_rfl

/-!

## C. The saturation count

-/

/-- The infimum loss is zero exactly at and above the active level count. -/
lemma zero_loss_iff (hU : ∀ i, 0 ≤ U i) (hI : ∀ i, 0 ≤ I i) :
    (∑ i, U i * I i) - capacity U I k = 0 ↔ (activeLevels U I).card ≤ k := by
  obtain ⟨t, ht, he⟩ := capacity_attained U I k
  rw [sub_eq_zero]
  constructor
  · intro h
    have hs := (layout_eq_incident_iff U I hU hI t).mp (he.symm.trans h.symm)
    exact (card_le_card hs).trans ((mem_layouts t U).mp ht).2
  · intro h
    have ha := (layout_eq_incident_iff U I hU hI _).mpr (Subset.refl (activeLevels U I))
    exact le_antisymm (ha.symm.trans_le (layoutPower_le_capacity _ U I hI h))
      (he.trans_le (layout_le_incident U I hU hI t))

/-- Adding a stage strictly improves capacity until all active levels are covered. -/
lemma capacity_lt_succ (hU : ∀ i, 0 ≤ U i) (hI : ∀ i, 0 ≤ I i)
    (hk : k < (activeLevels U I).card) : capacity U I k < capacity U I (k + 1) := by
  obtain ⟨t, ht, he⟩ := capacity_attained U I k
  have hn : ¬ activeLevels U I ⊆ t :=
    fun h => hk.not_ge ((card_le_card h).trans ((mem_layouts t U).mp ht).2)
  obtain ⟨u, hu, hmiss⟩ := not_subset.mp hn
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hu
  obtain ⟨huj, hij⟩ := (mem_filter.mp hj).2
  have hc : (insert (U j) t).card ≤ k + 1 := by
    rw [card_insert_of_notMem hmiss]
    exact Nat.add_le_add_right ((mem_layouts t U).mp ht).2 1
  rw [he]
  refine lt_of_lt_of_le ?_ (layoutPower_le_capacity _ U I hI hc)
  apply sum_lt_sum
  · intro i _
    apply mul_le_mul_of_nonneg_right _ (hI i)
    rcases (bias_nonneg t (· ≤ U i)).eq_or_lt with hz | hp
    · exact hz.symm.le.trans (bias_nonneg _ _)
    obtain ⟨hm, hl⟩ := bias_spec _ _ hp
    exact le_bias _ _ (mem_insert_of_mem hm) hl
  · refine ⟨j, mem_univ _, mul_lt_mul_of_pos_right ?_ hij⟩
    refine lt_of_lt_of_le ?_ (le_bias _ _ (mem_insert_self (U j) t) le_rfl)
    refine (bias_le_stop t (hU j)).lt_of_ne fun h => hmiss ?_
    exact h ▸ (bias_spec t (· ≤ U j) (huj.trans_eq h.symm)).1

end ClassicalMechanics.DirectConverter
