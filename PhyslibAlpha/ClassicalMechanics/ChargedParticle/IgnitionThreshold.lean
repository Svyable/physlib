/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.SpaceCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Ignition and sustained heater power

A single inequality at the space charge threshold determines all positive fixed points.

## i. Overview

Write a for the thermal gain, b for the incremental direct gain after recirculation,
S for the saturation drive and L for the residual demand. Below S each further watt of
heater power returns a + b watts. Above S it returns only a watts. When a is less
than one and L is positive, the two affine balances can meet the identity only if the
surplus at S is nonnegative.

A strict surplus gives two distinct positive fixed points. At equality the two drives
coincide. Shutdown remains a fixed point in either case. These are steady electrical
balances of the assumed source and converter, conditional on the availability of fuel.

## ii. Key results

- `sustained_iff` tests existence without dividing by a possibly vanishing excess gain.
- `running_iff` classifies every positive fixed point, including the critical case.
- `passive_shutdown` excludes a sustained operating point without net source gain.

## iii. Table of contents

- A. Balance at saturation
- B. The two operating points
- C. Passive supply

## iv. References

* The cycle and current assumptions are specified in `SpaceCharge`.
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.DirectConverter

variable {a b S L x : ℝ}

/-!

## A. Balance at saturation

-/

/-- Positive heater power returned exactly after one cycle. -/
def Running (a b S L x : ℝ) : Prop := 0 < x ∧ heaterStep a b S L x = x

/-- Ignition drive on the unsaturated branch, used for a + b greater than one. -/
def ignition (a b L : ℝ) : ℝ := L / (a + b - 1)

/-- Sustained drive on the saturated branch, used for a less than one. -/
def operating (a b S L : ℝ) : ℝ := (b * S - L) / (1 - a)

lemma shutdown_fixed (a b S : ℝ) (hS : 0 ≤ S) (hL : 0 ≤ L) :
    heaterStep a b S L 0 = 0 := by
  rw [heaterStep, min_eq_left hS, mul_zero, mul_zero, add_zero, zero_sub,
    max_eq_left (neg_nonpos.mpr hL)]

lemma running_balance (hx : 0 < x) :
    Running a b S L x ↔ a * x + b * min x S - L = x := by
  constructor
  · rintro ⟨_, he⟩
    unfold heaterStep at he
    exact (max_choice _ _).resolve_left (fun h => hx.ne (h.symm.trans he)) |>.symm.trans he
  · intro h
    exact ⟨hx, by rw [heaterStep, h, max_eq_right hx.le]⟩

lemma running_requires_supply (ha : a < 1) (hL : 0 < L) (hx : Running a b S L x) :
    L ≤ (a + b - 1) * S := by
  have he := (running_balance hx.1).mp hx
  rcases le_total x S with h | h
  · rw [min_eq_left h] at he
    have hg : 0 < a + b - 1 :=
      pos_of_mul_pos_left (show 0 < (a + b - 1) * x by linarith) hx.1.le
    exact le_trans (by linarith : L ≤ (a + b - 1) * x) (mul_le_mul_of_nonneg_left h hg.le)
  · rw [min_eq_right h] at he
    linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ha.le)]

lemma excess_gain (hS : 0 < S) (hL : 0 < L) (h : L ≤ (a + b - 1) * S) :
    0 < a + b - 1 :=
  pos_of_mul_pos_left (hL.trans_le h) hS.le

/-!

## B. The two operating points

-/

lemma ignition_running (hS : 0 < S) (hL : 0 < L) (h : L ≤ (a + b - 1) * S) :
    Running a b S L (ignition a b L) := by
  have hg := excess_gain hS hL h
  have hi : ignition a b L ≤ S := (div_le_iff₀ hg).mpr (by rwa [mul_comm])
  rw [running_balance (show 0 < ignition a b L from div_pos hL hg), min_eq_left hi, ignition]
  linarith [div_mul_cancel₀ L hg.ne']

lemma operating_ge (ha : a < 1) (h : L ≤ (a + b - 1) * S) :
    S ≤ operating a b S L :=
  (le_div_iff₀ (sub_pos.mpr ha)).mpr (by linarith)

lemma operating_running (ha : a < 1) (hS : 0 < S) (h : L ≤ (a + b - 1) * S) :
    Running a b S L (operating a b S L) := by
  have hi := operating_ge ha h
  rw [running_balance (hS.trans_le hi), min_eq_right hi, operating]
  linarith [div_mul_cancel₀ (b * S - L) (sub_pos.mpr ha).ne']

/-- A positive operating point exists exactly when the return at saturation
covers the heater and the remaining demand. -/
lemma sustained_iff (ha : a < 1) (hS : 0 < S) (hL : 0 < L) :
    (∃ x, Running a b S L x) ↔ L ≤ (a + b - 1) * S :=
  ⟨fun ⟨_, hx⟩ => running_requires_supply ha hL hx, fun h => ⟨_, operating_running ha hS h⟩⟩

/-- Complete classification, including coalescence of the two roots. -/
lemma running_iff (ha : a < 1) (hS : 0 < S) (hL : 0 < L) :
    Running a b S L x ↔ L ≤ (a + b - 1) * S ∧
      (x = ignition a b L ∨ x = operating a b S L) := by
  constructor
  · intro hx
    have h := running_requires_supply ha hL hx
    have he := (running_balance hx.1).mp hx
    refine ⟨h, ?_⟩
    rcases le_total x S with hi | hi
    · rw [min_eq_left hi] at he
      exact Or.inl ((eq_div_iff (excess_gain hS hL h).ne').mpr (by linarith))
    · rw [min_eq_right hi] at he
      exact Or.inr ((eq_div_iff (sub_pos.mpr ha).ne').mpr (by linarith))
  · rintro ⟨h, rfl | rfl⟩
    · exact ignition_running hS hL h
    · exact operating_running ha hS h

lemma strict_separation (ha : a < 1) (hS : 0 < S) (hL : 0 < L)
    (h : L < (a + b - 1) * S) :
    ignition a b L < S ∧ S < operating a b S L :=
  ⟨(div_lt_iff₀ (excess_gain hS hL h.le)).mpr (by rwa [mul_comm]),
    (lt_div_iff₀ (sub_pos.mpr ha)).mpr (by linarith)⟩

lemma critical_drives (ha : a < 1) (hS : 0 < S) (hL : 0 < L)
    (h : L = (a + b - 1) * S) :
    ignition a b L = S ∧ operating a b S L = S :=
  ⟨(div_eq_iff (excess_gain hS hL h.le).ne').mpr (by rwa [mul_comm]),
    (div_eq_iff (sub_pos.mpr ha).ne').mpr (by linarith)⟩

/-!

## C. Passive supply

-/

/-- No positive fixed point for a passive plasma under positive residual demand
and subunit thermal return. -/
lemma passive_shutdown {ι : Type*} [Fintype ι] (U I : ι → ℝ) (A : Plant) (s : Finset ℝ)
    (hU : ∀ i, 0 ≤ U i) (hI : ∀ i, 0 ≤ I i) (hr : 0 ≤ A.recirculation)
    (hm : 0 ≤ margin A) (hg : sourceGain U I ≤ 1) (ha : A.heat * sourceGain U I < 1)
    (hS : 0 < S) (hL : 0 < L) :
    ¬ ∃ x, Running (A.heat * sourceGain U I) (margin A * strictPower U I s) S L x := by
  rw [sustained_iff ha hS hL, not_le]
  exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (passive_gain_le_one U I A s hU hI hr hm hg)) hS.le) hL

end ClassicalMechanics.DirectConverter
