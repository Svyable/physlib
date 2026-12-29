/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.FlaggedHolevo

/-!
# Rigidity of optimal binary spin measurements

An optimal report cannot change the conditional live probability.

## i. Overview

Separate the information about a message from the information about
residual randomness of the raw detector bit. Strict concavity rules out
that randomness for optimal nonconstant detectors. The associated quantum
Bayes update thus preserves the live trace on possible histories.

## ii. Key results

- `step_slack` charges random raw outcomes against capacity.
- `optimal_raw` forces deterministic endpoint inputs on the support.
- `advance_pos` preserves nonzero live mass over every finite interval.
- `condition_alive` controls both ordinary and degenerate reports.

## iii. Table of contents

- A. Information spent on random raw outcomes
- B. Live support under evolution and reporting

## iv. References

Binary entropy concavity in Mathlib and the open flow and measurement
updates in `QuantumInfo.Measurements.RetainedSpinMemory`.
-/

@[expose] public section
noncomputable section

namespace GuessTrial.OpenSpin.Holevo

open Matrix BinaryChannel BinaryChannel.Feedback Real
open scoped ComplexOrder

/-! ## A. Information spent on random raw outcomes -/

variable {M D : Type*} [Fintype M] [Fintype D] [DecidableEq D]

/-- The report carries information about the raw bit even after the
message is known. This consumes part of the detector capacity. -/
lemma finite_slack (μ : ProbDistribution M) (a b : Prob) (u : M → Prob) :
    finiteInfo μ (fun i ↦ Receptor.mix (u i) a b) +
      ∑ i, (μ i : ℝ) * info a b (u i) ≤ capacity a b := by
  let v := ∑ i, (μ i : ℝ) * (u i : ℝ)
  have hv : v ≤ 1 := by
    apply le_trans _ μ.normalized.le
    exact Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (μ i).2.1 (u i).2.2
  let p : Prob := ⟨v, Finset.sum_nonneg (fun i _ ↦ mul_nonneg (μ i).2.1 (u i).2.1), hv⟩
  have affine (x y : ℝ) :
      ∑ i, (μ i : ℝ) * ((1 - (u i : ℝ)) * x + (u i : ℝ) * y) =
        (1 - (p : ℝ)) * x + (p : ℝ) * y := by
    change _ = (1 - v) * x + v * y
    simp only [v, mul_add, ← mul_assoc, mul_sub, mul_one, Finset.sum_add_distrib,
      ← Finset.sum_mul, Finset.sum_sub_distrib, μ.normalized]
  have he : ∑ i, (μ i : ℝ) * (Receptor.mix (u i) a b : ℝ) =
      (Receptor.mix p a b : ℝ) := affine a b
  apply le_trans _ (info_le a b p)
  rw [finiteInfo, he]
  simp only [info, mul_sub, Finset.sum_sub_distrib, affine]
  linarith

lemma step_slack [Nonempty M] (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) (a b : Prob) (u : M → Prob) :
    step w (fun i ↦ Receptor.mix (u i) a b) + ∑ i, w i * info a b (u i) ≤
      (∑ i, w i) * capacity a b := by
  obtain ⟨μ, h⟩ := posterior w hw
  have hs := Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ hw i)
  conv_lhs => rw [h]
  rw [step_scale, step_prior]
  simpa only [mul_add, Finset.mul_sum, mul_assoc] using
    mul_le_mul_of_nonneg_left (finite_slack μ a b u) hs

/-- For a nonconstant detector, an optimal query has deterministic raw
outcomes on every message of positive mass. -/
lemma optimal_raw [Nonempty M] (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) (a b : Prob) (u : M → Prob)
    (he : step w (fun i ↦ Receptor.mix (u i) a b) = (∑ i, w i) * capacity a b)
    (i : M) (hi : 0 < w i) : a = b ∨ (u i : ℝ) = 0 ∨ (u i : ℝ) = 1 := by
  by_contra! h
  have hn (j : M) : 0 ≤ info a b (u j) := by
    rw [info, sub_nonneg]
    exact strictConcave_binEntropy.concaveOn.2 a.2 b.2 (sub_nonneg.mpr (u j).2.2)
      (u j).2.1 (sub_add_cancel _ _)
  have hp : 0 < info a b (u i) := by
    rw [info, sub_pos]
    exact strictConcave_binEntropy.2 a.2 b.2 (fun e ↦ h.1 (Subtype.ext e))
      (sub_pos.mpr (lt_of_le_of_ne (u i).2.2 h.2.2))
      (lt_of_le_of_ne (u i).2.1 (Ne.symm h.2.1)) (sub_add_cancel _ _)
  have hs := Finset.single_le_sum (f := fun j ↦ w j * info a b (u j))
    (fun j _ ↦ mul_nonneg (hw j) (hn j)) (Finset.mem_univ i)
  linarith only [he, step_slack w hw a b u, (mul_pos hi hp).trans_le hs]

/-! ## B. Live support under evolution and reporting -/

/-- A finite matrix exponential is injective. The inverse need not preserve
positivity, since it is applied only to zero. -/
lemma advance_pos {J R : Type*} [Fintype J] [Fintype R] {H : Op D} (hH : Hᴴ = H)
    (L : J → Op D) (B : R → Op D) {t : ℝ} (ht : 0 ≤ t) (x : Memory D)
    (hx : 0 < (alive x : ℝ)) : 0 < (alive (advance hH L B ht x) : ℝ) := by
  let y := advance hH L B ht x
  by_contra! hz
  have hn := Complex.nonneg_iff.mp y.positive.trace_nonneg
  have hy : y.live = 0 :=
    y.positive.trace_eq_zero_iff.mp (Complex.ext (le_antisymm hz hn.1) hn.2.symm)
  have hh := congrArg (flow (drift H L B) L (-t)) hy
  change flow (drift H L B) L (-t) (flow (drift H L B) L t x.live) = _ at hh
  rw [← flow_add, neg_add_cancel, flow_zero, map_zero] at hh
  simp [alive, hh] at hx

/-- Conditional surviving trace is unchanged by a possible observation if
the two report likelihoods coincide or the raw bit is deterministic. -/
lemma condition_alive (A : Probe D) (x : Memory D) (a b : Prob)
    (h : a = b ∨ (raw A x : ℝ) = 0 ∨ (raw A x : ℝ) = 1)
    (hp : 0 < (Receptor.mix (raw A x) a b : ℝ)) :
    (alive (condition A x a b) : ℝ) = (alive x : ℝ) := by
  have hs := split_live A x
  change (raw A x : ℝ) + _ = (alive x : ℝ) at hs
  have he := congrArg (fun X : Op D ↦ (trace X).re) (recover A x a b)
  simp only [weighted, trace_add, Complex.add_re, trace_smul, Complex.real_smul,
    Complex.re_ofReal_mul] at he
  apply mul_left_cancel₀ hp.ne'
  refine he.trans ?_
  change (a : ℝ) * (trace (sandwich A.no x.live)).re + (b : ℝ) * (raw A x : ℝ) =
    ((1 - (raw A x : ℝ)) * (a : ℝ) + (raw A x : ℝ) * (b : ℝ)) * (alive x : ℝ)
  rw [eq_sub_of_add_eq' hs]
  rcases h with h | h | h
  · rw [h]
    ring
  · rw [h]
    ring
  · have hx : (alive x : ℝ) = 1 := by
      linarith only [hs, h, branch_nonneg x A.no, (alive x).2.2]
    rw [h, hx]
    ring

end GuessTrial.OpenSpin.Holevo

end
