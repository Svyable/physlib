/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringPatternBound

/-!
# Missing-pattern certificates for the oblique triple

Six mixed patterns are mandatory at 98.4 percent visibility, with a seventh at 99.4 percent.

## i. Overview

The integer witnesses separate six individual mixed corners and the pair
of equal-sign corners. Every bound on a squared norm is checked on all
27 ternary nodes. All strict score comparisons use the same denominator.

## ii. Key results

- `Steering.mixed_required` excludes five labels.
- `Steering.diagonal_required` excludes six labels.

## iii. Table of contents

- A. Integer certificates
- B. Mandatory patterns

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

variable {F : Finset ℕ} {v : ℝ}

/-! ## A. Integer certificates -/

lemma list_forced {c : ℝ} (h : HitsLists v F) (hv : c ≤ v) (D : Separator) (L : List ℕ)
    (hd : Separates D L) (hs : 1200060 < c * scoreNum D ∧ 0 ≤ (scoreNum D : ℝ)) :
    ∃ k ∈ L, k ∈ F :=
  h D L hd (hs.1.trans_le (mul_le_mul_of_nonneg_right hv hs.2))

lemma force1 (h : HitsLists v F) (hv : 984/1000 ≤ v) : 1 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨64064, -333, -2147, 4884⟩,
      ⟨-333, 64064, -2147, 4884⟩,
      ⟨-7287, -7287, 39997, 0⟩⟩
    [1] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

lemma force2 (h : HitsLists v F) (hv : 984/1000 ≤ v) : 2 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨64281, -4678, 2277, 4752⟩,
      ⟨-2823, 62886, 192, 0⟩,
      ⟨-1742, -7766, 43128, 4752⟩⟩
    [2] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

lemma force3 (h : HitsLists v F) (hv : 984/1000 ≤ v) : 3 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨62886, -2823, 192, 0⟩,
      ⟨-4678, 64281, 2277, -4752⟩,
      ⟨-7766, -1742, 43128, -4752⟩⟩
    [3] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

lemma force4 (h : HitsLists v F) (hv : 984/1000 ≤ v) : 4 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨62886, -2823, 192, 0⟩,
      ⟨-4678, 64281, 2277, 4752⟩,
      ⟨-7766, -1742, 43128, 4752⟩⟩
    [4] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

lemma force5 (h : HitsLists v F) (hv : 984/1000 ≤ v) : 5 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨64281, -4678, 2277, -4752⟩,
      ⟨-2823, 62886, 192, 0⟩,
      ⟨-1742, -7766, 43128, -4752⟩⟩
    [5] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

lemma force6 (h : HitsLists v F) (hv : 984/1000 ≤ v) : 6 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨64064, -333, -2147, -4884⟩,
      ⟨-333, 64064, -2147, -4884⟩,
      ⟨-7287, -7287, 39997, 0⟩⟩
    [6] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

lemma force07 (h : HitsLists v F) (hv : 994/1000 ≤ v) : 0 ∈ F ∨ 7 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨67899, 2657, 3307, 0⟩,
      ⟨2657, 67899, 3307, 0⟩,
      ⟨3476, 3476, 38248, 0⟩⟩
    [0, 7] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

/-! ## B. Mandatory patterns -/

lemma mixed_required (h : HitsLists v F) (hv : 984/1000 ≤ v) :
    ({1, 2, 3, 4, 5, 6} : Finset ℕ) ⊆ F := by
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact force1 h hv
  · exact force2 h hv
  · exact force3 h hv
  · exact force4 h hv
  · exact force5 h hv
  · exact force6 h hv

lemma diagonal_required (h : HitsLists v F) (hv : 994/1000 ≤ v) : 7 ≤ F.card := by
  have hm := mixed_required h (by linarith)
  rcases force07 h hv with h0 | h7
  · exact (by decide : 7 ≤ ({0, 1, 2, 3, 4, 5, 6} : Finset ℕ).card).trans
      (Finset.card_le_card (Finset.insert_subset h0 hm))
  · exact (by decide : 7 ≤ ({7, 1, 2, 3, 4, 5, 6} : Finset ℕ).card).trans
      (Finset.card_le_card (Finset.insert_subset h7 hm))

end Steering
