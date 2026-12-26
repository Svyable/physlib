/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.ClassicalMechanics.Kuramoto.Cut
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Finite-time drift across a Kuramoto cut

An overloaded cut forces linear phase displacement in a rotating frame.

## i. Overview

Take real lifts of all phases. Apply the mean value theorem to their sum on one
side of the cut. A single intermediate time preserves internal cancellation.
The aggregate reference rate R for a frame rotating at Ω is the cut size times Ω.

## ii. Key results

- `cut_drift_le` bounds displacement from below on any positive time interval.
- `cut_drift_unbounded` rules out bounded tracking at an overloaded rate.

## iii. Table of contents

- A. Finite-time obstruction

## iv. References

The model follows `Physlib.ClassicalMechanics.Kuramoto.Basic`.
-/

@[expose] public section

namespace ClassicalMechanics.KuramotoNetwork

variable {ι : Type} [Fintype ι] [DecidableEq ι] (S : KuramotoNetwork ι)

/-!
## A. Finite-time obstruction
-/

/-- Accumulated displacement relative to an aggregate reference rate is at least
the cut overload times elapsed time. Times are given in the real coordinate of Time. -/
lemma cut_drift_le {θ : Time → ι → ℝ} (hθ : S.EquationOfMotion θ)
    (A : Finset ι) (R : ℝ) {a b : ℝ} (hab : a < b) :
    (|R - ∑ i ∈ A, S.frequency i| - ∑ i ∈ A, ∑ j ∈ Aᶜ, S.coupling i j) * (b - a) ≤
      |R * (b - a) - ((∑ i ∈ A, θ ⟨b⟩ i) - ∑ i ∈ A, θ ⟨a⟩ i)| := by
  let f (t : ℝ) := ∑ i ∈ A, θ ⟨t⟩ i
  let v (t : ℝ) := ∑ i ∈ A, S.phaseVelocity (θ ⟨t⟩) i
  have hd (t : ℝ) : HasDerivAt f (v t) t := by
    apply HasDerivAt.fun_sum (A := fun i s => θ ⟨s⟩ i)
      (A' := fun i => S.phaseVelocity (θ ⟨t⟩) i) (u := A)
    intro i _
    rw [← (hθ ⟨t⟩ i).2]
    exact Time.hasDerivAt_mk_of_differentiableAt (hθ ⟨t⟩ i).1
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f v hab
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have he := (eq_div_iff (sub_pos.mpr hab).ne').mp hc
  have hb := S.velocity_correction_le (θ ⟨c⟩) A
  rw [Finset.sum_sub_distrib] at hb
  have h := abs_sub_abs_le_abs_sub (R - ∑ i ∈ A, S.frequency i)
    (v c - ∑ i ∈ A, S.frequency i)
  rw [sub_sub_sub_cancel_right] at h
  change |v c - ∑ i ∈ A, S.frequency i| ≤ _ at hb
  change _ ≤ |R * (b - a) - (f b - f a)|
  rw [← he, ← sub_mul, abs_mul, abs_of_pos (sub_pos.mpr hab)]
  exact mul_le_mul_of_nonneg_right ((sub_le_sub_left hb _).trans h) (sub_pos.mpr hab).le

/-- Starting at any time, the lifted cut displacement eventually exceeds any
nonnegative tolerance if the required net interaction exceeds cut capacity. -/
lemma cut_drift_unbounded {θ : Time → ι → ℝ} (hθ : S.EquationOfMotion θ)
    (A : Finset ι) (R : ℝ)
    (hov : (∑ i ∈ A, ∑ j ∈ Aᶜ, S.coupling i j) < |R - ∑ i ∈ A, S.frequency i|)
    (a B : ℝ) (hB : 0 ≤ B) :
    ∃ b : ℝ, a < b ∧ B < |R * (b - a) - ((∑ i ∈ A, θ ⟨b⟩ i) - ∑ i ∈ A, θ ⟨a⟩ i)| := by
  let d := |R - ∑ i ∈ A, S.frequency i| - ∑ i ∈ A, ∑ j ∈ Aᶜ, S.coupling i j
  have hd : 0 < d := sub_pos.mpr hov
  have ht := lt_add_of_pos_right a (div_pos (show 0 < B + 1 by linarith) hd)
  refine ⟨_, ht, lt_of_lt_of_le ?_ (S.cut_drift_le hθ A R ht)⟩
  rw [add_sub_cancel_left, mul_div_cancel₀ _ hd.ne']
  exact lt_add_one B

end ClassicalMechanics.KuramotoNetwork
