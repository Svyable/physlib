/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringExclusions
public import QuantumInfo.Measurements.SteeringPrecision
import Mathlib.Tactic.Module

/-!
# An interval with exactly six hidden labels

Three antipodal pairs suffice at 98.6 percent visibility and six distinct signs remain mandatory.

## i. Overview

The three pair sums of the observables supply the directions of three
antipodal pairs of hidden blocks. Allocate their scalar parts so they sum
to the unconditional state. The three reports select opposite ends of
these pairs. Independent integer witnesses show that no label can be removed.

## ii. Key results

- `Steering.six_from_pairs` constructs a six-label model for any triple meeting three radius tests.
- `Steering.six_interval` exhibits a nontrivial plateau of the minimum label count.

## iii. Table of contents

- A. Antipodal pairs
- B. Scalar tests
- C. Exact cardinality

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

variable {A B C : HermitianMat Qubit ℂ} {v : ℝ}

/-! ## A. Antipodal pairs -/

/-- Two opposite blocks for each of three directions. -/
def sixBlocks (G H : Fin 3 → HermitianMat Qubit ℂ) (i : Bool × Fin 3) :=
  if i.1 then G i.2 else H i.2

lemma six_select (G H : Fin 3 → HermitianMat Qubit ℂ) (b : Fin 3 → Bool) :
    Covered (sixBlocks G H) (∑ i, if b i then G i else H i) := by
  intro f
  rw [map_sum, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [sixBlocks, Bool.false_eq_true, ↓reduceIte]
  split
  · exact (le_max_left _ _).trans (le_add_of_nonneg_right (le_max_right _ _))
  · exact (le_max_left _ _).trans (le_add_of_nonneg_left (le_max_right _ _))

lemma six_from_pairs {r s t : ℝ} (hu : r + s + t = 2)
    (ha : InRadius (B + C) r) (hb : InRadius (A + C) s) (hc : InRadius (A + B) t) :
    6 ∈ labelSizes A B C := by
  let U := (1 : HermitianMat Qubit ℂ)
  let G := ![(1/8 : ℝ) • (r • U + (B + C)), (1/8 : ℝ) • (s • U + (A + C)),
    (1/8 : ℝ) • (t • U + (A + B))]
  let H := ![(1/8 : ℝ) • (r • U - (B + C)), (1/8 : ℝ) • (s • U - (A + C)),
    (1/8 : ℝ) • (t • U - (A + B))]
  have h8 : (0 : ℝ) ≤ 1/8 := by norm_num
  have ht : t = 2 - r - s := by linarith
  refine ⟨Bool × Fin 3, inferInstance, by simp, (cover_iff_hidden _ _ _).mp
    ⟨sixBlocks G H, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro ⟨d, i⟩
    cases d <;> fin_cases i
    · exact smul_nonneg h8 ha.2
    · exact smul_nonneg h8 hb.2
    · exact smul_nonneg h8 hc.2
    · exact smul_nonneg h8 ha.1
    · exact smul_nonneg h8 hb.1
    · exact smul_nonneg h8 hc.1
  · rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [sixBlocks, Fin.sum_univ_three, G, H, U, ht, CPTPMap.uniform_matrix, Qubit]
    module
  · convert six_select G H ![false, true, true] using 1
    simp [Fin.sum_univ_three, G, H, U, ht, noisy, signedCoord]
    module
  · convert six_select G H ![true, false, true] using 1
    simp [Fin.sum_univ_three, G, H, U, ht, noisy, signedCoord]
    module
  · convert six_select G H ![true, true, false] using 1
    simp [Fin.sum_univ_three, G, H, U, ht, noisy, signedCoord]
    module

/-! ## B. Scalar tests -/

lemma radius_sq {r : ℝ} (ha : A.trace = 0) (hr : 0 ≤ r) (hs : radial A ^ 2 ≤ r ^ 2) :
    InRadius A r := by
  have h := (sq_le_sq₀ (by unfold radial; positivity : 0 ≤ radial A) hr).mp hs
  refine ⟨(block_radius_iff ha).mpr h, ?_⟩
  rw [sub_eq_add_neg, block_radius_iff (T := -A) (by simp [HermitianMat.trace_neg, ha])]
  simpa only [radial, norm_neg] using h

lemma six_endpoint (P : Triad) :
    let u := (986/1000 : ℝ)
    6 ∈ labelSizes (u • testA P) (u • testB P) (u • testC P) := by
  dsimp only
  refine six_from_pairs (by norm_num : (6418/10000 : ℝ) + 6418/10000 + 7164/10000 = 2)
    ?_ ?_ ?_
  all_goals
    refine radius_sq ?_ (by norm_num) ?_
    · simp [HermitianMat.trace_add, HermitianMat.trace_smul, testA, testB, testC, axis_trace]
  · have h := test_length P 0 (986/1000) (986/1000)
    rw [zero_smul, zero_add] at h
    rw [h]; norm_num
  · have h := test_length P (986/1000) 0 (986/1000)
    rw [zero_smul, add_zero] at h
    rw [h]; norm_num
  · have h := test_length P (986/1000) (986/1000) 0
    rw [zero_smul, add_zero] at h
    rw [h]; norm_num

/-! ## C. Exact cardinality -/

lemma six_interval (P : Triad) (hv : v ∈ Set.Icc (984/1000 : ℝ) (986/1000)) :
    IsLeast (labelSizes (v • testA P) (v • testB P) (v • testC P)) 6 := by
  have ht : v ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> linarith [hv.1, hv.2]
  have he := (label_visibility_iff (by decide : 0 < 6)
    (by constructor <;> norm_num : (986/1000 : ℝ) ∈ Set.Icc 0 1)).mp
    (fitsLabels_iff.mpr (six_endpoint P))
  refine ⟨fitsLabels_iff.mp ((label_visibility_iff (by decide : 0 < 6) ht).mpr
    (hv.2.trans he)), ?_⟩
  rintro n ⟨I, inst, rfl, hm⟩
  obtain ⟨F, hf, hw⟩ := pattern_bound P hm
  exact (by decide : 6 ≤ ({1, 2, 3, 4, 5, 6} : Finset ℕ).card).trans
    ((Finset.card_le_card (mixed_required hw hv.1)).trans hf)

end Steering
