/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringExclusions

/-!
# A finite obstruction to four labels

Seventeen sign lists rule out every four-label model at 93 percent visibility.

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

lemma force01 (h : HitsLists v F) (hv : 930/1000 ≤ v) : 0 ∈ F ∨ 1 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨79048, 11088, -4854, 15395⟩,
      ⟨11088, 79048, -4854, 15395⟩,
      ⟨1483, 1483, 27540, 0⟩⟩
    [0, 1] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

lemma force13 (h : HitsLists v F) (hv : 930/1000 ≤ v) : 1 ∈ F ∨ 3 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨68773, 996, -3101, 8907⟩,
      ⟨-679, 59504, 4045, 0⟩,
      ⟨-20131, -4163, 57858, -14398⟩⟩
    [1, 3] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

lemma force15 (h : HitsLists v F) (hv : 930/1000 ≤ v) : 1 ∈ F ∨ 5 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨59504, -679, 4045, 0⟩,
      ⟨996, 68773, -3101, 8907⟩,
      ⟨-4163, -20131, 57858, -14398⟩⟩
    [1, 5] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

lemma force16 (h : HitsLists v F) (hv : 930/1000 ≤ v) : 1 ∈ F ∨ 6 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨65535, 4064, -8832, 0⟩,
      ⟨4064, 65535, -8832, 0⟩,
      ⟨-17313, -17313, 42930, 0⟩⟩
    [1, 6] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

lemma force23 (h : HitsLists v F) (hv : 930/1000 ≤ v) : 2 ∈ F ∨ 3 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨79472, -11306, -2084, 15518⟩,
      ⟨-11306, 79472, -2084, -15518⟩,
      ⟨802, 802, 26228, 0⟩⟩
    [2, 3] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

lemma force26 (h : HitsLists v F) (hv : 930/1000 ≤ v) : 2 ∈ F ∨ 6 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨59504, -679, 4045, 0⟩,
      ⟨996, 68773, -3101, -8907⟩,
      ⟨-4163, -20131, 57858, 14398⟩⟩
    [2, 6] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

lemma force45 (h : HitsLists v F) (hv : 930/1000 ≤ v) : 4 ∈ F ∨ 5 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨79472, -11306, -2084, -15518⟩,
      ⟨-11306, 79472, -2084, 15518⟩,
      ⟨802, 802, 26228, 0⟩⟩
    [4, 5] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

lemma force46 (h : HitsLists v F) (hv : 930/1000 ≤ v) : 4 ∈ F ∨ 6 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨68773, 996, -3101, -8907⟩,
      ⟨-679, 59504, 4045, 0⟩,
      ⟨-20131, -4163, 57858, 14398⟩⟩
    [4, 6] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

lemma force67 (h : HitsLists v F) (hv : 930/1000 ≤ v) : 6 ∈ F ∨ 7 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨79048, 11088, -4854, -15395⟩,
      ⟨11088, 79048, -4854, -15395⟩,
      ⟨1483, 1483, 27540, 0⟩⟩
    [6, 7] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

lemma force024 (h : HitsLists v F) (hv : 930/1000 ≤ v) : 0 ∈ F ∨ 2 ∈ F ∨ 4 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨63005, -7706, 8425, 10000⟩,
      ⟨-7706, 63005, 8425, 10000⟩,
      ⟨-6395, -6395, 65713, 20000⟩⟩
    [0, 2, 4] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

lemma force025 (h : HitsLists v F) (hv : 930/1000 ≤ v) : 0 ∈ F ∨ 2 ∈ F ∨ 5 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨72337, -9307, 12487, 4545⟩,
      ⟨1347, 60408, 2471, 4545⟩,
      ⟨13689, -16999, 56944, 9091⟩⟩
    [0, 2, 5] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

lemma force034 (h : HitsLists v F) (hv : 930/1000 ≤ v) : 0 ∈ F ∨ 3 ∈ F ∨ 4 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨60408, 1347, 2471, 4545⟩,
      ⟨-9307, 72337, 12487, 4545⟩,
      ⟨-16999, 13689, 56944, 9091⟩⟩
    [0, 3, 4] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

lemma force124 (h : HitsLists v F) (hv : 930/1000 ≤ v) : 1 ∈ F ∨ 2 ∈ F ∨ 4 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨58498, -12213, -6322, 16667⟩,
      ⟨-12213, 58498, -6322, 16667⟩,
      ⟨-23121, -23121, 50418, 16667⟩⟩
    [1, 2, 4] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

lemma force257 (h : HitsLists v F) (hv : 930/1000 ≤ v) : 2 ∈ F ∨ 5 ∈ F ∨ 7 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨72337, -9307, 12487, -4545⟩,
      ⟨1347, 60408, 2471, -4545⟩,
      ⟨13689, -16999, 56944, -9091⟩⟩
    [2, 5, 7] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

lemma force347 (h : HitsLists v F) (hv : 930/1000 ≤ v) : 3 ∈ F ∨ 4 ∈ F ∨ 7 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨60408, 1347, 2471, -4545⟩,
      ⟨-9307, 72337, 12487, -4545⟩,
      ⟨-16999, 13689, 56944, -9091⟩⟩
    [3, 4, 7] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

lemma force356 (h : HitsLists v F) (hv : 930/1000 ≤ v) : 3 ∈ F ∨ 5 ∈ F ∨ 6 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨58498, -12213, -6322, -16667⟩,
      ⟨-12213, 58498, -6322, -16667⟩,
      ⟨-23121, -23121, 50418, -16667⟩⟩
    [3, 5, 6] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

lemma force357 (h : HitsLists v F) (hv : 930/1000 ≤ v) : 3 ∈ F ∨ 5 ∈ F ∨ 7 ∈ F := by
  have hw := list_forced h hv
    ⟨⟨63005, -7706, 8425, -10000⟩,
      ⟨-7706, 63005, 8425, -10000⟩,
      ⟨-6395, -6395, 65713, -20000⟩⟩
    [3, 5, 7] (by unfold Separates nodeSafe; decide) (by norm_num [scoreNum])
  simpa using hw

/-! ## B. Boolean check -/

set_option synthInstance.maxSize 4096 in
lemma five_patterns : ∀ a b c d e f g h : Fin 2,
    ((decide (a = 1) || decide (b = 1)) &&
      (decide (b = 1) || decide (d = 1)) &&
      (decide (b = 1) || decide (f = 1)) &&
      (decide (b = 1) || decide (g = 1)) &&
      (decide (c = 1) || decide (d = 1)) &&
      (decide (c = 1) || decide (g = 1)) &&
      (decide (e = 1) || decide (f = 1)) &&
      (decide (e = 1) || decide (g = 1)) &&
      (decide (g = 1) || decide (h = 1)) &&
      (decide (a = 1) || decide (c = 1) || decide (e = 1)) &&
      (decide (a = 1) || decide (c = 1) || decide (f = 1)) &&
      (decide (a = 1) || decide (d = 1) || decide (e = 1)) &&
      (decide (b = 1) || decide (c = 1) || decide (e = 1)) &&
      (decide (c = 1) || decide (f = 1) || decide (h = 1)) &&
      (decide (d = 1) || decide (e = 1) || decide (h = 1)) &&
      (decide (d = 1) || decide (f = 1) || decide (g = 1)) &&
      (decide (d = 1) || decide (f = 1) || decide (h = 1))) = true →
    5 ≤ a.val + b.val + c.val + d.val + e.val + f.val + g.val + h.val := by
  decide +kernel

/-! ## C. Hitting-set bound -/

lemma four_excluded (h : HitsLists v F) (hv : 930/1000 ≤ v) : 5 ≤ F.card := by
  let b (i : ℕ) : Fin 2 := if i ∈ F then 1 else 0
  have hs : (∑ i ∈ Finset.range 8, (b i).val) ≤ F.card := by
    have he (i : ℕ) : (b i).val = if i ∈ F then 1 else 0 := by
      by_cases hi : i ∈ F <;> simp [b, hi]
    simp only [he, Finset.sum_boole, Nat.cast_id]
    exact Finset.card_le_card fun i hi => (Finset.mem_filter.mp hi).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hs
  apply le_trans _ hs
  apply five_patterns
  have he (i : ℕ) : b i = 1 ↔ i ∈ F := by simp [b]
  have h01 := force01 h hv
  have h13 := force13 h hv
  have h15 := force15 h hv
  have h16 := force16 h hv
  have h23 := force23 h hv
  have h26 := force26 h hv
  have h45 := force45 h hv
  have h46 := force46 h hv
  have h67 := force67 h hv
  have h024 := force024 h hv
  have h025 := force025 h hv
  have h034 := force034 h hv
  have h124 := force124 h hv
  have h257 := force257 h hv
  have h347 := force347 h hv
  have h356 := force356 h hv
  have h357 := force357 h hv
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, he]
  try simp only [or_assoc]
  repeat' apply And.intro
  all_goals assumption

end Steering
