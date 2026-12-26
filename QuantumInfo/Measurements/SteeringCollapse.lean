/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringTetrahedron
public import QuantumInfo.Measurements.SteeringInterior
public import QuantumInfo.Measurements.SteeringLabels

/-!
# The exact transition to four labels

For independent settings an optimal response tetrahedron attains the four-label threshold.

## i. Overview

The even-parity tetrahedron gives strictly positive visibility. At the optimal
visibility the support-ratio theorem supplies a model and independence forces
its responses to be invertible. The rank bound rules out three labels at every
positive visibility, so the transition is to exactly four.

## ii. Key results

- `Steering.tetrahedron_maximum` reduces the threshold to a maximum over four cube points.
- `Steering.exact_four_noise` identifies the full interval with minimum four.
- `Steering.seven_to_four` places the transition strictly between zero and full noise.

## iii. Table of contents

- A. Positive visibility
- B. Optimal tetrahedron
- C. Exact cardinality

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

variable {A B C : HermitianMat Qubit ℂ} {t : ℝ}

/-! ## A. Positive visibility -/

/-- The four even-parity response columns. -/
def parityResponses : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,1,1,1; 1,1,-1,-1; 1,-1,1,-1; 1,-1,-1,1]

/-- The signed Hadamard matrix divided by four. -/
def parityInverse : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 4 : ℝ) • parityResponses

lemma parity_weights (i : Fin 4) : 0 < parityInverse i 0 := by
  fin_cases i <;> norm_num [parityInverse, parityResponses]

lemma parity_simplex : CubeSimplex parityResponses parityInverse := by
  refine ⟨?_, ?_, ?_, fun i => (parity_weights i).le⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> intro i <;> fin_cases i <;> norm_num [parityResponses]
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_four, parityInverse, parityResponses,
        Matrix.one_apply]

lemma tetra_bounds {M N : Matrix (Fin 4) (Fin 4) ℝ} (hs : CubeSimplex M N)
    (A B C : HermitianMat Qubit ℂ) : tetraVisibility N A B C ∈ Set.Icc (0 : ℝ) 1 := by
  unfold tetraVisibility
  constructor
  · refine Finset.le_inf' _ _ fun i _ => ?_
    unfold rowLimit
    split
    · rename_i hr
      exact le_min zero_le_one (div_nonneg (hs.2.2.2 i) hr.le)
    · exact zero_le_one
  · apply Finset.inf'_le_of_le _ (Finset.mem_univ 0)
    unfold rowLimit
    split
    · exact min_le_left _ _
    · exact le_rfl

lemma four_positive (ha : A.trace = 0) (hb : B.trace = 0) (hc : C.trace = 0) :
    0 < criticalVisibility 4 A B C := by
  have hp : 0 < tetraVisibility parityInverse A B C := by
    rw [tetraVisibility, Finset.lt_inf'_iff]
    intro i _
    unfold rowLimit
    split
    · rename_i hr
      exact lt_min zero_lt_one (div_pos (parity_weights i) hr)
    · exact zero_lt_one
  have ht := tetra_bounds parity_simplex A B C
  exact hp.trans_le ((label_visibility_iff (by decide : 0 < 4) ht).mp
    (tetra_model ha hb hc ht parity_simplex le_rfl))

/-! ## B. Optimal tetrahedron -/

/-- Maximize the minimum of four explicit scalar ratios over response tetrahedra.
No density matrices are optimization variables in this formula. -/
lemma tetrahedron_maximum (ha : A.trace = 0) (hb : B.trace = 0) (hc : C.trace = 0)
    (hi : LinearIndependent ℝ ![(1 : HermitianMat Qubit ℂ), A, B, C]) :
    IsGreatest {v : ℝ | ∃ M N, CubeSimplex M N ∧ v = tetraVisibility N A B C}
      (1 - collapseNoise A B C) := by
  rw [collapseNoise, sub_sub_cancel]
  have hu (M N : Matrix (Fin 4) (Fin 4) ℝ) (hs : CubeSimplex M N) :
      tetraVisibility N A B C ≤ criticalVisibility 4 A B C := by
    have ht := tetra_bounds hs A B C
    exact (label_visibility_iff (by decide : 0 < 4) ht).mp (tetra_model ha hb hc ht hs le_rfl)
  have ht := critical_bounds (by decide : 0 < 4) A B C
  have hf := (label_visibility_iff (A := A) (B := B) (C := C) (by decide : 0 < 4) ht).mpr le_rfl
  obtain ⟨M, N, hs, he⟩ := (tetrahedron_iff ha hb hc hi ⟨four_positive ha hb hc, ht.2⟩).mp hf
  refine ⟨⟨M, N, hs, le_antisymm he (hu M N hs)⟩, ?_⟩
  rintro _ ⟨P, Q, hp, rfl⟩
  exact hu P Q hp

/-! ## C. Exact cardinality -/

lemma four_minimum_iff (hi : LinearIndependent ℝ ![(1 : HermitianMat Qubit ℂ), A, B, C])
    (ht : 0 < t) :
    IsLeast (labelSizes (t • A) (t • B) (t • C)) 4 ↔ FitsLabels (t • A) (t • B) (t • C) 4 := by
  refine ⟨fun h => fitsLabels_iff.mpr h.1, fun h => ⟨fitsLabels_iff.mp h, ?_⟩⟩
  rintro n ⟨I, inst, rfl, e, r, s, u, hr, hs, hu⟩
  have hl := active_states_ge_four_of_independent _ _ _ (target_independent hi ht)
    one_ne_zero one_ne_zero one_ne_zero e r s u hr hs hu
  unfold activeStates at hl
  calc
    _ ≤ _ := hl
    _ ≤ ({i | (e.distr i : ℝ) ≠ 0} : Set I).ncard := Set.ncard_image_le
    _ ≤ Nat.card I := Set.ncard_le_card _
    _ = _ := Nat.card_eq_fintype_card

/-- Full noise is excluded because every setting then coincides with the uninformative one. -/
lemma exact_four_noise (hi : LinearIndependent ℝ ![(1 : HermitianMat Qubit ℂ), A, B, C])
    (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    IsLeast (labelSizes ((1 - t) • A) ((1 - t) • B) ((1 - t) • C)) 4 ↔
      collapseNoise A B C ≤ t :=
  (four_minimum_iff hi (sub_pos.mpr ht.2)).trans (collapse_iff ⟨ht.1, ht.2.le⟩)

/-- There is a positive noise interval with seven labels and a later interval with four
or fewer. The two endpoints need not coincide. -/
lemma seven_to_four (ha : A.trace = 0) (hb : B.trace = 0) (hc : C.trace = 0)
    (h : IsLeast (labelSizes A B C) 7) :
    0 < 1 - criticalVisibility 6 A B C ∧
      1 - criticalVisibility 6 A B C ≤ collapseNoise A B C ∧ collapseNoise A B C < 1 := by
  exact ⟨sub_pos.mpr (six_strict h),
    sub_le_sub_left (visibility_mono (by decide : 0 < 4) (by decide : 4 ≤ 6) A B C) 1,
    sub_lt_self 1 (four_positive ha hb hc)⟩

end Steering
