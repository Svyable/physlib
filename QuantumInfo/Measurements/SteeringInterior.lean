/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringThreshold
import Mathlib.Tactic.Module

/-!
# Seven hidden labels in the interior

The seven-label region contains a nonempty open subset of the space of traceless triples.

## i. Overview

Any strict contraction of a compatible triple leaves slack at a common center.
The slack condition is open in all three observables. The six-label region is
closed. Intersecting the two open conditions gives robust seven-label examples,
including every strict contraction above the critical six-label visibility.

## ii. Key results

- `Steering.seven_window` characterizes the entire seven-label interval along a ray.
- `Steering.seven_interior` gives simultaneous robustness in all nine real coordinates.
- `Steering.open_seven_nonempty` specializes to a concrete oblique triple.

## iii. Table of contents

- A. Strict compatibility
- B. The seven-label interval
- C. Openness in the observables

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

variable {A B C : HermitianMat Qubit ℂ} {t : ℝ}

/-! ## A. Strict compatibility -/

/-- The four distances have a strict total budget about a traceless center. -/
def StrictFit (A B C : HermitianMat Qubit ℂ) : Prop :=
  ∃ W : HermitianMat Qubit ℂ, W.trace = 0 ∧ ∑ i, radial (W + vertices A B C i) < 4

lemma interval_of_radial {T : HermitianMat Qubit ℂ} {r : ℝ}
    (ht : T.trace = 0) (hr : radial T ≤ r) : InRadius T r := by
  have hl := radial_length ht
  exact ⟨hl.shift_le hr, by rw [sub_eq_add_neg]; exact hl.neg.shift_le hr⟩

lemma strict_center (ha : A.trace = 0) (hb : B.trace = 0) (hc : C.trace = 0)
    (h : StrictFit A B C) : FitsCenter A B C := by
  obtain ⟨W, hw, hs⟩ := h
  let r (i : Fin 4) := radial (W + vertices A B C i)
  obtain ⟨l, hl, _, ht⟩ := spend_slack r hs.le 0
  have hi (i : Fin 4) : InRadius (W + vertices A B C i) (r i + l i) := by
    apply interval_of_radial _ (le_add_of_nonneg_right (hl i))
    fin_cases i <;> simp [vertices, HermitianMat.trace_add, HermitianMat.trace_sub,
      HermitianMat.trace_neg, hw, ha, hb, hc]
  rw [Fin.sum_univ_four] at ht
  refine ⟨W, r 0 + l 0, r 1 + l 1, r 2 + l 2, r 3 + l 3, ht, ?_, ?_, ?_, ?_⟩
  · rw [show W + A + B + C = W + (A + B + C) by module]
    exact hi 0
  · rw [show W + A - B - C = W + (A - B - C) by module]
    exact hi 1
  · rw [show W - A + B - C = W + (-A + B - C) by module]
    exact hi 2
  · rw [show W - A - B + C = W + (-A - B + C) by module]
    exact hi 3

lemma strict_contraction (ha : A.trace = 0) (hb : B.trace = 0) (hc : C.trace = 0)
    (h : FitsCenter A B C) (ht : 0 ≤ t) (hu : t < 1) :
    StrictFit (t • A) (t • B) (t • C) := by
  obtain ⟨W, hw, hs, _⟩ := balanced_center ha hb hc h
  have he : W.trace = 0 := by
    simpa [vertices, HermitianMat.trace_add, ha, hb, hc] using hw 0
  refine ⟨t • W, by rw [HermitianMat.trace_smul, he, mul_zero], ?_⟩
  have hv (i : Fin 4) : vertices (t • A) (t • B) (t • C) i = t • vertices A B C i := by
    fin_cases i <;> simp [vertices, smul_add, smul_sub]
  calc
    _ = t * ∑ i, radial (W + vertices A B C i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hv, ← smul_add, radial, radial, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht,
        mul_div_assoc]
    _ < 4 := by linarith [mul_le_mul_of_nonneg_left hs ht]

/-! ## B. The seven-label interval -/

lemma compatible_of_minimum {k : ℕ} (ha : A.trace = 0) (hb : B.trace = 0) (hc : C.trace = 0)
    (h : IsLeast (labelSizes A B C) k) : FitsCenter A B C := by
  obtain ⟨I, inst, _, hm⟩ := h.1
  exact (triple_center_iff ha hb hc).mp ⟨I, inst, hm⟩

lemma six_strict (h : IsLeast (labelSizes A B C) 7) : criticalVisibility 6 A B C < 1 := by
  apply lt_of_not_ge
  intro he
  have ht := (label_visibility_iff (by decide : 0 < 6) (Set.right_mem_Icc.mpr zero_le_one)).mpr he
  rw [one_smul, one_smul, one_smul] at ht
  exact (by decide : ¬ (7 : ℕ) ≤ 6) (h.2 (fitsLabels_iff.mp ht))

lemma seven_window (h : IsLeast (labelSizes A B C) 7) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast (labelSizes (t • A) (t • B) (t • C)) 7 ↔ criticalVisibility 6 A B C < t := by
  have hu : 1 ≤ criticalVisibility 7 A B C := by
    apply (label_visibility_iff (by decide : 0 < 7) (Set.right_mem_Icc.mpr zero_le_one)).mp
    simpa only [one_smul] using fitsLabels_iff.mpr h.1
  rw [minimum_iff, label_visibility_iff (by decide : 0 < 7) ht]
  change (_ ∧ ¬ FitsLabels _ _ _ 6) ↔ _
  rw [label_visibility_iff (by decide : 0 < 6) ht, not_le, and_iff_right (ht.2.trans hu)]

/-- Every positive noise tolerance contains a strictly noisy seven-label example. -/
lemma small_noise_seven (h : IsLeast (labelSizes A B C) 7) {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, 1 - t < ε ∧
      IsLeast (labelSizes (t • A) (t • B) (t • C)) 7 := by
  obtain ⟨t, ht, hu⟩ := exists_between (max_lt (six_strict h) (show 1 - ε < 1 by linarith))
  obtain ⟨hc, he⟩ := max_lt_iff.mp ht
  have hp := (critical_bounds (by decide : 0 < 6) A B C).1.trans_lt hc
  exact ⟨t, ⟨hp, hu⟩, by linarith, (seven_window h ⟨hp.le, hu.le⟩).mpr hc⟩

/-! ## C. Openness in the observables -/

/-- The ambient space of three unbiased settings, before imposing any positivity constraints. -/
def tracelessTriples : Set (HermitianMat Qubit ℂ × HermitianMat Qubit ℂ × HermitianMat Qubit ℂ) :=
  {p | p.1.trace = 0 ∧ p.2.1.trace = 0 ∧ p.2.2.trace = 0}

/-- The set of triples with exact finite cardinality seven. -/
def sevenRegion : Set tracelessTriples :=
  {p | IsLeast (labelSizes p.val.1 p.val.2.1 p.val.2.2) 7}

/-- A ray in the space of traceless settings. -/
def attenuated (ha : A.trace = 0) (hb : B.trace = 0) (hc : C.trace = 0) (t : ℝ) :
    tracelessTriples :=
  ⟨(t • A, t • B, t • C), by
    change (t • A).trace = 0 ∧ (t • B).trace = 0 ∧ (t • C).trace = 0
    simp [HermitianMat.trace_smul, ha, hb, hc]⟩

lemma strict_open : IsOpen {p : tracelessTriples | StrictFit p.val.1 p.val.2.1 p.val.2.2} := by
  unfold StrictFit
  rw [Set.ofPred_exists]
  apply isOpen_iUnion
  intro W
  by_cases hw : W.trace = 0
  · simp only [hw, true_and]
    apply isOpen_lt _ continuous_const
    simp only [Fin.sum_univ_four]
    simp [vertices, radial]
    fun_prop
  · simp [hw]

lemma seven_interior (ha : A.trace = 0) (hb : B.trace = 0) (hc : C.trace = 0)
    (h : IsLeast (labelSizes A B C) 7) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hs : criticalVisibility 6 A B C < t) : attenuated ha hb hc t ∈ interior sevenRegion := by
  have hf : IsClosed {p : tracelessTriples | FitsLabels p.val.1 p.val.2.1 p.val.2.2 6} :=
    fits_closed 6 (by fun_prop) (by fun_prop) (by fun_prop)
  refine interior_maximal ?_ (strict_open.inter hf.isOpen_compl) ?_
  · rintro p ⟨hp, hn⟩
    obtain ⟨ha', hb', hc'⟩ := p.property
    exact minimum_iff.mpr ⟨seven_of_center ha' hb' hc' (strict_center ha' hb' hc' hp), hn⟩
  · exact ⟨strict_contraction ha hb hc (compatible_of_minimum ha hb hc h) ht.1.le ht.2,
      fun hm => hs.not_ge ((label_visibility_iff (by decide : 0 < 6) ⟨ht.1.le, ht.2.le⟩).mp hm)⟩

lemma open_seven_nonempty : (interior sevenRegion).Nonempty := by
  have h := seven_labels pauliTriad (by constructor <;> norm_num : FullDirection (2/3) (2/3) (1/3))
    (by norm_num : (0 : ℝ) < 1/4) (by norm_num)
  obtain ⟨t, ht, _, hm⟩ := small_noise_seven h (by norm_num : (0 : ℝ) < 1)
  exact ⟨_, seven_interior (axis_trace _ _ _ _) (axis_trace _ _ _ _) (axis_trace _ _ _ _)
    h ht ((seven_window h ⟨ht.1.le, ht.2.le⟩).mp hm)⟩

end Steering
