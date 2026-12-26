/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringSeparator

/-!
# From qubit states to finite hitting sets

A hidden model must hit each list certified by a sufficiently strong separator.

## i. Overview

Average the score over the model. Unbiased reports cancel the row offsets.
The remaining terms are exactly the measured Pauli correlations. A large
average forces a large individual score and hence the specified sign pattern.

## ii. Key results

- `Steering.gain_mean` computes the observed score of any integer witness.
- `Steering.pattern_bound` bounds the size of a hitting set by the label count.

## iii. Table of contents

- A. Observed correlations
- B. Hitting sets

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

variable {I : Type} [Fintype I] {v : ℝ}

/-! ## A. Observed correlations -/

/-- Score numerator in units of one twelfth of the visibility. -/
def scoreNum (D : Separator) : ℤ :=
  8 * D.r.x - 2 * D.r.y - D.r.z - 2 * D.s.x + 8 * D.s.y - D.s.z -
    2 * D.t.x - 2 * D.t.y + 4 * D.t.z

lemma row_mean (P : Triad) (a : ProbeRow) (e : MEnsemble Qubit I)
    (r : I → ProbDistribution Bool) (x y z : ℝ)
    (hr : response e r = noisy (v • axisVector P x y z) 1) :
    ∑ i, (e.distr i : ℝ) * (bias (r i) * rowGain a ((e.states i).exp_val P.z)
      ((e.states i).exp_val P.x) ((e.states i).exp_val P.y)) =
      v * (a.x * x + a.y * y + a.z * z) := by
  have hm := report_mean _ (by simp [HermitianMat.trace_smul, axis_trace]) e r hr
  obtain ⟨hx, hy, hz⟩ := axis_corr P x y z
  calc
    _ = (a.x : ℝ) * corr P.z (response e r) + (a.y : ℝ) * corr P.x (response e r) +
        (a.z : ℝ) * corr P.y (response e r) - (a.b : ℝ) * ∑ i, (e.distr i : ℝ) * bias (r i) := by
      simp only [corr_response, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by unfold rowGain; ring
    _ = _ := by rw [hm, hr, scale_corr, scale_corr, scale_corr, hx, hy, hz]; ring

lemma gain_mean (P : Triad) (D : Separator) (e : MEnsemble Qubit I)
    (r s t : I → ProbDistribution Bool) (hr : response e r = noisy (v • testA P) 1)
    (hs : response e s = noisy (v • testB P) 1) (ht : response e t = noisy (v • testC P) 1) :
    ∑ i, (e.distr i : ℝ) * localGain D (bias (r i)) (bias (s i)) (bias (t i))
      ((e.states i).exp_val P.z) ((e.states i).exp_val P.x) ((e.states i).exp_val P.y) =
      v * scoreNum D / 12 := by
  unfold testA at hr
  unfold testB at hs
  unfold testC at ht
  unfold localGain
  simp only [mul_add, Finset.sum_add_distrib]
  rw [row_mean P D.r e r _ _ _ hr, row_mean P D.s e s _ _ _ hs, row_mean P D.t e t _ _ _ ht]
  unfold scoreNum
  push_cast
  ring

/-! ## B. Hitting sets -/

/-- Every witness exceeding its budget forces the set to meet its list. -/
def HitsLists (v : ℝ) (F : Finset ℕ) : Prop :=
  ∀ (D : Separator) (L : List ℕ), Separates D L → 1200060 < v * scoreNum D → ∃ k ∈ L, k ∈ F

lemma pattern_hits (P : Triad) (e : MEnsemble Qubit I)
    (r s t : I → ProbDistribution Bool) (hr : response e r = noisy (v • testA P) 1)
    (hs : response e s = noisy (v • testB P) 1) (ht : response e t = noisy (v • testC P) 1) :
    HitsLists v (Finset.univ.image fun i => patternId (bias (r i)) (bias (s i)) (bias (t i))) := by
  let tag := fun i => patternId (bias (r i)) (bias (s i)) (bias (t i))
  intro D L hd hg
  have he := gain_mean P D e r s t hr hs ht
  by_contra! hn
  have hu (i : I) : localGain D (bias (r i)) (bias (s i)) (bias (t i))
      ((e.states i).exp_val P.z) ((e.states i).exp_val P.x) ((e.states i).exp_val P.y) ≤
        100005 := by
    by_contra! hx
    have hb := triad_direction P (e.states i) ((e.states i).exp_val P.z)
      ((e.states i).exp_val P.x) ((e.states i).exp_val P.y)
    have hm := separator_sound hd (bias_sq _) (bias_sq _) (bias_sq _) (by linarith) hx
    exact hn (tag i) hm (Finset.mem_image_of_mem tag (Finset.mem_univ i))
  have hs' := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hu i) (e.distr i).2.1
  rw [he, ← Finset.sum_mul, e.distr.normalized] at hs'
  linarith

lemma pattern_bound (P : Triad)
    (h : HiddenTriple I (noisy (v • testA P) 1) (noisy (v • testB P) 1)
      (noisy (v • testC P) 1)) : ∃ F : Finset ℕ, F.card ≤ Fintype.card I ∧ HitsLists v F := by
  obtain ⟨e, r, s, t, hr, hs, ht⟩ := h
  refine ⟨_, ?_, pattern_hits P e r s t hr hs ht⟩
  exact Finset.card_image_le.trans (by simp)

end Steering
