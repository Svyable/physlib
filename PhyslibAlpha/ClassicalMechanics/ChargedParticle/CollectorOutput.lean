/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.RecoveryLoss
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!

# Exact output control with a common voltage scale

A single scale factor on an optimal limiting layout realizes every positive subcapacity target.

## i. Overview

Increasing the common voltage scale can abruptly remove a group from a collector.
The output is therefore not assumed continuous. At each scale, routing assigns every
group to one of the original stages or the bypass. There are finitely many assignments.

Among assignments realized while meeting or exceeding the requested power, choose the
largest coefficient of power per unit scale. Reduce the scale to the target divided
by this coefficient. All previous assignments remain feasible. If rerouting increased
output above the target, the new coefficient would contradict maximality.

## ii. Key results

- `scale_to_target` adjusts a fixed layout without adding or moving stages independently.
- `strictPower_eq_iff` characterizes the attainable range, including zero capacity.

## iii. Table of contents

- A. Finite routing
- B. Exact targets

## iv. References

* W. L. Barr and R. W. Moir, Test Results on Plasma Direct Converters. [ref: barr_moir_1983]
  The common voltage scaling result is a consequence of the ideal routing assumptions.
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.DirectConverter

open Finset

variable {ι : Type*} [Fintype ι] (U I : ι → ℝ) (s : Finset ℝ)

/-!

## A. Finite routing

-/

/-- A realized assignment records the original stage voltage for each group. -/
def RoutesAt (x : ℝ) (f : ι → ↥(insert 0 s)) : Prop :=
  ∀ i, bias (s.image (x * ·)) (· < U i) = x * (f i : ℝ)

omit [Fintype ι] in
lemma exists_route (x : ℝ) : ∃ f, RoutesAt U s x f := by
  have h (i : ι) : ∃ v : ↥(insert 0 s),
      bias (s.image (x * ·)) (· < U i) = x * (v : ℝ) := by
    rcases (bias_nonneg (s.image (x * ·)) (· < U i)).eq_or_lt with hz | hp
    · exact ⟨⟨0, mem_insert_self _ _⟩, hz.symm.trans (mul_zero x).symm⟩
    obtain ⟨v, hv, he⟩ := mem_image.mp (bias_spec _ _ hp).1
    exact ⟨⟨v, mem_insert_of_mem hv⟩, he.symm⟩
  exact Classical.axiomOfChoice h

lemma route_power {x : ℝ} {f : ι → ↥(insert 0 s)} (h : RoutesAt U s x f) :
    strictPower U I (s.image (x * ·)) = x * ∑ i, (f i : ℝ) * I i := by
  unfold strictPower
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by rw [h i, mul_assoc]

/-- Decreasing a positive scale keeps every previously productive stage feasible. -/
lemma route_le_lower_scale (hI : ∀ i, 0 ≤ I i) {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x)
    {f : ι → ↥(insert 0 s)} (h : RoutesAt U s x f) :
    y * (∑ i, (f i : ℝ) * I i) ≤ strictPower U I (s.image (y * ·)) := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hI i)
  by_cases hv : 0 < (f i : ℝ)
  · have hp := mul_pos (hy.trans_le hyx) hv
    have hm := (mem_insert.mp (f i).property).resolve_left hv.ne'
    have hl := (bias_spec _ _ (hp.trans_eq (h i).symm)).2
    rw [h i] at hl
    exact le_bias _ _ (mem_image_of_mem (y * ·) hm)
      ((mul_le_mul_of_nonneg_right hyx hv.le).trans_lt hl)
  · exact (mul_nonpos_of_nonneg_of_nonpos hy.le (not_lt.mp hv)).trans (bias_nonneg _ _)

/-!

## B. Exact targets

-/

/-- Every positive target below the inclusive power of this same layout can be hit
exactly by a single common multiplier strictly between zero and one. -/
lemma scale_to_target (hI : ∀ i, 0 ≤ I i) {P : ℝ} (hp : 0 < P) (hlt : P < layoutPower U I s) :
    ∃ y : ℝ, 0 < y ∧ y < 1 ∧ strictPower U I (s.image (y * ·)) = P := by
  classical
  let slope := fun f : ι → ↥(insert 0 s) => ∑ i, (f i : ℝ) * I i
  let good := fun f : ι → ↥(insert 0 s) =>
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ RoutesAt U s x f ∧ P ≤ x * slope f
  have he : (univ.filter good).Nonempty := by
    have hc := hp.trans hlt
    obtain ⟨r, hlo, hr⟩ := exists_between ((div_lt_one hc).mpr hlt)
    obtain ⟨f, hf⟩ := exists_route U s r
    refine ⟨f, mem_filter.mpr ⟨mem_univ _, r, (div_pos hp hc).trans hlo, hr, hf, ?_⟩⟩
    exact ((div_lt_iff₀ hc).mp hlo).le.trans
      ((scale_layout U I s hI hr).trans_eq (route_power U I s hf))
  obtain ⟨f, hf, hmax⟩ := exists_max_image _ slope he
  obtain ⟨x, hx, hx1, hroute, hpx⟩ := (mem_filter.mp hf).2
  have hm := pos_of_mul_pos_right (hp.trans_le hpx) hx.le
  let y := P / slope f
  have hy : 0 < y := div_pos hp hm
  have hyx : y ≤ x := (div_le_iff₀ hm).mpr hpx
  have heq : y * slope f = P := div_mul_cancel₀ _ hm.ne'
  have hl := heq.ge.trans (route_le_lower_scale U I s hI hy hyx hroute)
  obtain ⟨g, hg⟩ := exists_route U s y
  have hmax' : slope g ≤ slope f := hmax g (mem_filter.mpr
    ⟨mem_univ _, y, hy, hyx.trans_lt hx1, hg, hl.trans_eq (route_power U I s hg)⟩)
  refine ⟨y, hy, hyx.trans_lt hx1, le_antisymm ?_ hl⟩
  exact (route_power U I s hg).trans_le ((mul_le_mul_of_nonneg_left hmax' hy.le).trans_eq heq)

/-- Zero is always feasible. Every positive value below capacity and no other
positive value is realized under strict transmission. -/
lemma strictPower_eq_iff (hI : ∀ i, 0 ≤ I i) (k : ℕ) (P : ℝ) :
    (∃ t : Finset ℝ, t.card ≤ k ∧ strictPower U I t = P) ↔
      P = 0 ∨ (0 < P ∧ P < capacity U I k) := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases (strictPower_nonneg t U I hI).eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨h, strictPower_lt_capacity t U I hI ht h⟩
  rintro (rfl | ⟨hp, hlt⟩)
  · exact ⟨∅, by simp, by simp [strictPower, bias]⟩
  obtain ⟨t, ht, he⟩ := capacity_attained U I k
  obtain ⟨y, _, _, hy⟩ := scale_to_target U I t hI hp (hlt.trans_eq he)
  exact ⟨_, card_image_le.trans ((mem_layouts t U).mp ht).2, hy⟩

end ClassicalMechanics.DirectConverter
