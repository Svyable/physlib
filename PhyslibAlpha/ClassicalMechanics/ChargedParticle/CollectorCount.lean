/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module


public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.StableLawson
import Mathlib.Tactic.Linarith

/-!

# Optimal collector count for electrical export

A finite maximum over stage counts controls all strict voltage configurations.

## i. Overview

Count the distinct positive stopping voltages carrying positive current.
Beyond this count, the limiting collector capacity has saturated. For nonnegative
stage costs the generation ceiling can only decrease. At a fixed temperature the
count maximizing the ceiling dominates other counts for every strict export target.
The maximizing count can change as the plasma heats up or the current saturates.

## ii. Key results

- `generation_le_envelope` bounds every natural stage count.
- `envelope_continuous` allows the optimizer to change with temperature.
- `count_products_eq` removes the unbounded stage search from the Lawson test.

## iii. Table of contents

- A. Finite search
- B. Temperature dependence
- C. Attainable confinement products

## iv. References

* The saturation identity is from `RecoveryLoss`. The electrical balance and
  density scaling are those of `ExportCeiling` and `Lawson`.
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.DirectConverter

open Finset

variable {ι : Type*} [Fintype ι] (U I : ι → ℝ) (A : Plant) (J : ℝ)

/-!

## A. Finite search

-/

/-- Without stages the only admissible voltage set is empty. -/
lemma capacity_zero : capacity U I 0 = 0 := by
  obtain ⟨s, hs, he⟩ := capacity_attained U I 0
  have hz := card_eq_zero.mp (Nat.eq_zero_of_le_zero ((mem_layouts s U).mp hs).2)
  rw [he, hz]
  simp [layoutPower, bias]

/-- Best generation ceiling, including the option of installing no collectors. -/
def generationEnvelope (T : ℝ) : ℝ :=
  (range ((activeLevels U I).card + 1)).sup' nonempty_range_add_one
    (fun k => generationLimit U I A k J T)

lemma envelope_count (T : ℝ) :
    ∃ k ≤ (activeLevels U I).card, generationEnvelope U I A J T = generationLimit U I A k J T := by
  obtain ⟨k, hk, he⟩ := exists_mem_eq_sup'
    (nonempty_range_add_one (n := (activeLevels U I).card))
    (fun k => generationLimit U I A k J T)
  exact ⟨k, Nat.le_of_lt_succ (mem_range.mp hk), he⟩

/-- The entire excess stage cost is lost once capacity saturates. -/
lemma excess_stage_loss (hU : ∀ i, 0 ≤ U i) (hI : ∀ i, 0 ≤ I i)
    {k : ℕ} (hk : (activeLevels U I).card ≤ k) (T : ℝ) :
    generationLimit U I A (activeLevels U I).card J T - generationLimit U I A k J T =
      ((k : ℝ) - (activeLevels U I).card) * A.stageLoad := by
  have he := sub_eq_zero.mp ((zero_loss_iff U I k hU hI).mpr hk)
  have he' := sub_eq_zero.mp ((zero_loss_iff U I _ hU hI).mpr (le_refl (activeLevels U I).card))
  rw [generationLimit, generationLimit, ← he, ← he', bypass, bypass, demand, demand]
  linarith

lemma generation_le_envelope (hU : ∀ i, 0 ≤ U i) (hI : ∀ i, 0 ≤ I i)
    (hs : 0 ≤ A.stageLoad) (k : ℕ) (T : ℝ) :
    generationLimit U I A k J T ≤ generationEnvelope U I A J T := by
  have small (j : ℕ) (hj : j ≤ (activeLevels U I).card) :
      generationLimit U I A j J T ≤ generationEnvelope U I A J T :=
    le_sup' (s := range ((activeLevels U I).card + 1))
      (fun r => generationLimit U I A r J T) (mem_range.mpr (Nat.lt_succ_of_le hj))
  rcases le_total k (activeLevels U I).card with h | h
  · exact small k h
  apply le_trans _ (small _ le_rfl)
  rw [← sub_nonneg, excess_stage_loss U I A J hU hI h]
  exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)) hs

/-!

## B. Temperature dependence

-/

lemma generationLimit_continuous (k : ℕ) : Continuous (generationLimit U I A k J) := by
  have hb : Continuous (bypass U I A k) :=
    (continuous_const.mul continuous_id).sub continuous_const
  have hw : Continuous (recoveryWeight I A J) :=
    continuous_const.mul (continuous_id.min continuous_const)
  exact hb.add ((continuous_const.max hw).mul continuous_const)

/-- The finite maximum is continuous even at a tie between two designs. -/
lemma envelope_continuous : Continuous (generationEnvelope U I A J) := by
  let f := fun k => generationLimit U I A k J
  have h := sup'_mem {g : ℝ → ℝ | Continuous g}
    (fun _ ha _ hb => Continuous.max ha hb)
    (range ((activeLevels U I).card + 1)) nonempty_range_add_one f
    (fun k _ => generationLimit_continuous U I A J k)
  have he : generationEnvelope U I A J =
      (range ((activeLevels U I).card + 1)).sup' nonempty_range_add_one f :=
    funext fun T => (Finset.sup'_apply nonempty_range_add_one f T).symm
  rw [he]
  exact h

/-!

## C. Attainable confinement products

-/

variable (B : Burn) {n T dt : ℝ} (X : ℝ)

/-- Allowance after optimizing over all stage counts and real layouts. -/
def bestAllowance (n T : ℝ) : ℝ :=
  lawsonAllowance B (sourceGain U I) n T (generationEnvelope U I A J T) X

/-- All stage counts give exactly the band determined by the best ceiling.
Membership still requires an actual strict layout, positive excess export and a
funded fixed point in the coupled system. -/
lemma count_products_eq (hU : ∀ i, 0 ≤ U i) (hI : ∀ i, 0 ≤ I i) (hs : 0 ≤ A.stageLoad)
    (hn : 0 < n) (hT : 0 < T) (hc : 0 < B.capacity) (he : 0 < B.efficiency) (hd : 0 < dt) :
    {z | ∃ k, z ∈ exportProducts B U I A k J n T dt X} =
      {z | LawsonBand (B.capacity * T) (burnSurplus B (sourceGain U I) n T)
        (bestAllowance U I A J B X n T) z} := by
  ext z
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk⟩
    rw [exportProducts_eq B U I A k J hI hn hT hc he hd X] at hk
    have hw := mul_pos hc hT
    have hz := (div_pos hw hk.1).trans hk.2.1
    obtain ⟨hl, hu⟩ := (lawson_band_iff hw hz).mp hk
    apply (lawson_band_iff hw hz).mpr
    refine ⟨hl, hu.trans_le ?_⟩
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub (generation_le_envelope U I A J hU hI hs k T)
        le_rfl) he.le) (sq_nonneg n))
  · intro h
    obtain ⟨k, _, hk⟩ := envelope_count U I A J T
    refine ⟨k, ?_⟩
    rw [exportProducts_eq B U I A k J hI hn hT hc he hd X, Set.mem_ofPred_eq, ← hk]
    exact h

end ClassicalMechanics.DirectConverter
