/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringExclusions

/-!
# A finite obstruction to four labels

Seventeen sign lists rule out every four-label model at 95.7 percent visibility.

## i. Overview

Each integer test requires some label with a pattern on its list.
A Boolean check on the eight possible signs shows that four patterns
cannot meet all the requirements at once. No determinism assumption is
made on any label.

## ii. Key results

- `Steering.five_patterns` gives the finite hitting-set inequality.
- `Steering.four_excluded` converts it to a minimum of five distinct patterns.

## iii. Table of contents

- A. Separating scores
- B. Boolean check
- C. Hitting-set bound

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

variable {F : Finset ℕ} {v : ℝ}

/-! ## A. Separating scores -/

lemma force13 (h : HitsLists v F) (hv : 957/1000 ≤ v) : 1 ∈ F ∨ 3 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨59619, 2478, 154, 6481⟩,
      ⟨-2995, 71912, 2217, 0⟩,
      ⟨-11621, -2024, 49954, -6481⟩⟩
    [1, 3] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

lemma force15 (h : HitsLists v F) (hv : 957/1000 ≤ v) : 1 ∈ F ∨ 5 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨71912, -2995, 2217, 0⟩,
      ⟨2478, 59619, 154, 6481⟩,
      ⟨-2024, -11621, 49954, -6481⟩⟩
    [1, 5] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

lemma force16 (h : HitsLists v F) (hv : 957/1000 ≤ v) : 1 ∈ F ∨ 6 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨65535, 4064, -8832, 0⟩,
      ⟨4064, 65535, -8832, 0⟩,
      ⟨-17313, -17313, 42930, 0⟩⟩
    [1, 6] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

lemma force25 (h : HitsLists v F) (hv : 957/1000 ≤ v) : 2 ∈ F ∨ 5 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨62133, -10634, 10090, 0⟩,
      ⟨-5550, 62561, 2251, 0⟩,
      ⟨3085, -17677, 60231, 0⟩⟩
    [2, 5] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

lemma force26 (h : HitsLists v F) (hv : 957/1000 ≤ v) : 2 ∈ F ∨ 6 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨71912, -2995, 2217, 0⟩,
      ⟨2478, 59619, 154, -6481⟩,
      ⟨-2024, -11621, 49954, 6481⟩⟩
    [2, 6] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

lemma force34 (h : HitsLists v F) (hv : 957/1000 ≤ v) : 3 ∈ F ∨ 4 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨62561, -5550, 2251, 0⟩,
      ⟨-10634, 62133, 10090, 0⟩,
      ⟨-17677, 3085, 60231, 0⟩⟩
    [3, 4] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

lemma force46 (h : HitsLists v F) (hv : 957/1000 ≤ v) : 4 ∈ F ∨ 6 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨59619, 2478, 154, -6481⟩,
      ⟨-2995, 71912, 2217, 0⟩,
      ⟨-11621, -2024, 49954, 6481⟩⟩
    [4, 6] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

lemma force012 (h : HitsLists v F) (hv : 957/1000 ≤ v) : 0 ∈ F ∨ 1 ∈ F ∨ 2 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨60540, -5087, 1621, 13491⟩,
      ⟨-3099, 61732, -1957, 5835⟩,
      ⟨-7758, -16902, 52678, 7656⟩⟩
    [0, 1, 2] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

lemma force014 (h : HitsLists v F) (hv : 957/1000 ≤ v) : 0 ∈ F ∨ 1 ∈ F ∨ 4 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨61732, -3099, -1957, 5835⟩,
      ⟨-5087, 60540, 1621, 13491⟩,
      ⟨-16902, -7758, 52678, 7656⟩⟩
    [0, 1, 4] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

lemma force024 (h : HitsLists v F) (hv : 957/1000 ≤ v) : 0 ∈ F ∨ 2 ∈ F ∨ 4 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨66643, -4068, 4184, 5556⟩,
      ⟨-4068, 66643, 4184, 5556⟩,
      ⟨-2245, -2245, 48328, 11111⟩⟩
    [0, 2, 4] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

lemma force124 (h : HitsLists v F) (hv : 957/1000 ≤ v) : 1 ∈ F ∨ 2 ∈ F ∨ 4 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨58498, -12213, -6322, 16667⟩,
      ⟨-12213, 58498, -6322, 16667⟩,
      ⟨-23121, -23121, 50418, 16667⟩⟩
    [1, 2, 4] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

lemma force356 (h : HitsLists v F) (hv : 957/1000 ≤ v) : 3 ∈ F ∨ 5 ∈ F ∨ 6 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨58498, -12213, -6322, -16667⟩,
      ⟨-12213, 58498, -6322, -16667⟩,
      ⟨-23121, -23121, 50418, -16667⟩⟩
    [3, 5, 6] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

lemma force357 (h : HitsLists v F) (hv : 957/1000 ≤ v) : 3 ∈ F ∨ 5 ∈ F ∨ 7 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨66643, -4068, 4184, -5556⟩,
      ⟨-4068, 66643, 4184, -5556⟩,
      ⟨-2245, -2245, 48328, -11111⟩⟩
    [3, 5, 7] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

lemma force367 (h : HitsLists v F) (hv : 957/1000 ≤ v) : 3 ∈ F ∨ 6 ∈ F ∨ 7 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨61732, -3099, -1957, -5835⟩,
      ⟨-5087, 60540, 1621, -13491⟩,
      ⟨-16902, -7758, 52678, -7656⟩⟩
    [3, 6, 7] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

lemma force567 (h : HitsLists v F) (hv : 957/1000 ≤ v) : 5 ∈ F ∨ 6 ∈ F ∨ 7 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨60540, -5087, 1621, -13491⟩,
      ⟨-3099, 61732, -1957, -5835⟩,
      ⟨-7758, -16902, 52678, -7656⟩⟩
    [5, 6, 7] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

lemma force0237 (h : HitsLists v F) (hv : 957/1000 ≤ v) : 0 ∈ F ∨ 2 ∈ F ∨ 3 ∈ F ∨ 7 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨67376, 2104, 9288, 3846⟩,
      ⟨2104, 67376, 9288, -3846⟩,
      ⟨3689, 3689, 55224, 0⟩⟩
    [0, 2, 3, 7] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

lemma force0457 (h : HitsLists v F) (hv : 957/1000 ≤ v) : 0 ∈ F ∨ 4 ∈ F ∨ 5 ∈ F ∨ 7 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨67376, 2104, 9288, -3846⟩,
      ⟨2104, 67376, 9288, 3846⟩,
      ⟨3689, 3689, 55224, 0⟩⟩
    [0, 4, 5, 7] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

/-! ## B. Boolean check -/

lemma five_patterns : ∀ a b c d e f g h : Bool,
    (b = true ∨ d = true) →
    (b = true ∨ f = true) →
    (b = true ∨ g = true) →
    (c = true ∨ f = true) →
    (c = true ∨ g = true) →
    (d = true ∨ e = true) →
    (e = true ∨ g = true) →
    (a = true ∨ b = true ∨ c = true) →
    (a = true ∨ b = true ∨ e = true) →
    (a = true ∨ c = true ∨ e = true) →
    (b = true ∨ c = true ∨ e = true) →
    (d = true ∨ f = true ∨ g = true) →
    (d = true ∨ f = true ∨ h = true) →
    (d = true ∨ g = true ∨ h = true) →
    (f = true ∨ g = true ∨ h = true) →
    (a = true ∨ c = true ∨ d = true ∨ h = true) →
    (a = true ∨ e = true ∨ f = true ∨ h = true) →
    5 ≤ a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat + g.toNat + h.toNat := by
  decide +kernel

/-! ## C. Hitting-set bound -/

lemma four_excluded (h : HitsLists v F) (hv : 957/1000 ≤ v) : 5 ≤ F.card := by
  let b (i : ℕ) := decide (i ∈ F)
  have hs : (∑ i ∈ Finset.range 8, (b i).toNat) ≤ F.card := by
    have he (i : ℕ) : (b i).toNat = if i ∈ F then 1 else 0 := by
      by_cases hi : i ∈ F <;> simp [b, hi]
    simp only [he, Finset.sum_boole, Nat.cast_id]
    exact Finset.card_le_card fun i hi => (Finset.mem_filter.mp hi).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hs
  apply le_trans _ hs
  apply five_patterns
  · simpa [b] using force13 h hv
  · simpa [b] using force15 h hv
  · simpa [b] using force16 h hv
  · simpa [b] using force25 h hv
  · simpa [b] using force26 h hv
  · simpa [b] using force34 h hv
  · simpa [b] using force46 h hv
  · simpa [b] using force012 h hv
  · simpa [b] using force014 h hv
  · simpa [b] using force024 h hv
  · simpa [b] using force124 h hv
  · simpa [b] using force356 h hv
  · simpa [b] using force357 h hv
  · simpa [b] using force367 h hv
  · simpa [b] using force567 h hv
  · simpa [b] using force0237 h hv
  · simpa [b] using force0457 h hv

end Steering
