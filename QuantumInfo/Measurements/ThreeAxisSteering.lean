/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringBall
import Mathlib.Tactic.Module

/-!
# Sharp three-axis visibility threshold

Three noisy orthogonal qubit settings have a common finite model exactly on the closed unit ball.

## i. Overview

Use three fair bits as a hidden label. Their signs select the three Bloch coordinates
of a qubit, and each setting reports the corresponding bit. Averaging over the other
two bits cancels both unwanted components. A second implementation uses only four
labels because each pair of bits can be independent even when the third is determined
by the first two.

The resulting sharp threshold separates the region where all pairs admit models
from the region where the three settings share one model. The final construction
realizes the noisy blocks with local channels on a maximally entangled pair.

## ii. Key results

- `Steering.eight_model` verifies the uniform eight-label ensemble.
- `Steering.parity_model` verifies a four-label realization of the same blocks.
- `Steering.visibility_ball_iff` characterizes independent noise levels.
- `Steering.triple_visibility_iff` gives the sharp equal visibility threshold.
- `Steering.pairwise_gap` characterizes the separation from pairwise compatibility.
- `Steering.three_axis_experiment` connects the result to optimal guessing.

## iii. Table of contents

- A. Hidden states and deterministic responses
- B. Eight labels and a four-label reduction
- C. Sharp visibility bounds
- D. Physical realization

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

variable {a b c : ℝ}

/-! ## A. Hidden states and deterministic responses -/

/-- Select the three signs from a uniform finite label. Every hidden state is a
normalized density matrix, including when the visibility vector has norm one. -/
def signEnsemble (P : Triad) (h : a ^ 2 + b ^ 2 + c ^ 2 ≤ 1)
    {I : Type*} [Fintype I] [Nonempty I] (f g k : I → Bool) : MEnsemble Qubit I where
  distr := ProbDistribution.uniform
  var i := {
    M := (1 / 2 : ℝ) • bloch P (signedCoord a (f i)) (signedCoord b (g i)) (signedCoord c (k i))
    nonneg := smul_nonneg (by norm_num) (ball_nonneg P (by rwa [signed_sq, signed_sq, signed_sq]))
    tr := by rw [HermitianMat.trace_smul, bloch_trace]; norm_num }

/-- Report one selected bit of the label with probability one. -/
def bitLaw {I : Type*} (f : I → Bool) (i : I) : ProbDistribution Bool :=
  ProbDistribution.constant (f i)

/-- The subnormalized block is the sum over matching labels with their original weights. -/
lemma sign_response (P : Triad) (h : a ^ 2 + b ^ 2 + c ^ 2 ≤ 1)
    {I : Type*} [Fintype I] [Nonempty I] (f g k r : I → Bool) (s : Bool) :
    response (signEnsemble P h f g k) (bitLaw r) s =
      ∑ i, (if r i = s then 1 / (Fintype.card I : ℝ) else 0) •
        ((1 / 2 : ℝ) • bloch P (signedCoord a (f i)) (signedCoord b (g i))
          (signedCoord c (k i))) := by
  unfold response
  refine Finset.sum_congr rfl fun i _ => ?_
  have hw : mass (signEnsemble P h f g k) (bitLaw r) i s =
      if r i = s then 1 / (Fintype.card I : ℝ) else 0 := by
    change (ProbDistribution.uniform i : ℝ) * (ProbDistribution.constant (r i) s : ℝ) = _
    rw [ProbDistribution.uniform_def, ProbDistribution.constant_def']
    split <;> simp
  rw [hw]
  rfl

/-! ## B. Eight labels and a four-label reduction -/

/-- The explicit ensemble of eight equally probable sign choices. -/
def eightStates (P : Triad) (h : a ^ 2 + b ^ 2 + c ^ 2 ≤ 1) :
    MEnsemble Qubit (Bool × Bool × Bool) :=
  signEnsemble P h Prod.fst (fun i => i.2.1) (fun i => i.2.2)

/-- Three independent fair bits realize every point of the closed ball. -/
lemma eight_model (P : Triad) (h : a ^ 2 + b ^ 2 + c ^ 2 ≤ 1) :
    HiddenTriple (Bool × Bool × Bool) (noisy P.z a) (noisy P.x b) (noisy P.y c) := by
  refine ⟨eightStates P h, bitLaw Prod.fst, bitLaw (fun i => i.2.1),
    bitLaw (fun i => i.2.2), ?_, ?_, ?_⟩
  all_goals
    funext s
    rw [eightStates, sign_response]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    cases s <;> simp [bloch, plane, signedCoord, noisy] <;> module

/-- With two fair bits, taking equality as the third bit multiplies their signs.
Each reported bit still averages out both other coordinates. -/
lemma parity_model (P : Triad) (h : a ^ 2 + b ^ 2 + c ^ 2 ≤ 1) :
    HiddenTriple (Bool × Bool) (noisy P.z a) (noisy P.x b) (noisy P.y c) := by
  let k : Bool × Bool → Bool := fun i => i.1 == i.2
  refine ⟨signEnsemble P h Prod.fst Prod.snd k, bitLaw Prod.fst, bitLaw Prod.snd,
    bitLaw k, ?_, ?_, ?_⟩
  all_goals
    funext s
    rw [sign_response]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    cases s <;> simp [k, bloch, plane, signedCoord, noisy] <;> module

/-! ## C. Sharp visibility bounds -/

/-- Existence of any common finite hidden ensemble is exactly the ball condition. -/
lemma visibility_ball_iff (P : Triad) (a b c : ℝ) :
    (∃ (I : Type) (_ : Fintype I), HiddenTriple I (noisy P.z a) (noisy P.x b) (noisy P.y c)) ↔
      a ^ 2 + b ^ 2 + c ^ 2 ≤ 1 := by
  constructor
  · rintro ⟨I, inst, h⟩
    exact necessary_ball P h
  · exact fun h => ⟨Bool × Bool × Bool, inferInstance, eight_model P h⟩

lemma equal_ball {t : ℝ} (ht : 0 ≤ t) :
    t ^ 2 + t ^ 2 + t ^ 2 ≤ 1 ↔ t ≤ 1 / Real.sqrt 3 := by
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < Real.sqrt 3)]
  have h : (t * Real.sqrt 3) ^ 2 = t ^ 2 + t ^ 2 + t ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  constructor
  · intro hl
    nlinarith [sq_nonneg (t * Real.sqrt 3 - 1)]
  · intro hl
    nlinarith [show 0 ≤ t * Real.sqrt 3 by positivity]

/-- The critical visibility is included in the finite model region. -/
lemma triple_visibility_iff (P : Triad) {t : ℝ} (ht : 0 ≤ t) :
    (∃ (I : Type) (_ : Fintype I), HiddenTriple I (noisy P.z t) (noisy P.x t) (noisy P.y t)) ↔
      t ≤ 1 / Real.sqrt 3 :=
  (visibility_ball_iff P t t t).trans (equal_ball ht)

lemma eight_boundary (P : Triad) :
    HiddenTriple (Bool × Bool × Bool) (noisy P.z (1 / Real.sqrt 3))
      (noisy P.x (1 / Real.sqrt 3)) (noisy P.y (1 / Real.sqrt 3)) :=
  eight_model P ((equal_ball (by positivity)).mpr le_rfl)

/-- Exact range where every pair admits a model but the triple has no common model. -/
lemma pairwise_gap (P : Triad) {t : ℝ} (ht : 0 ≤ t) :
    ((∃ (I : Type) (_ : Fintype I), HiddenPair I (noisy P.z t) (noisy P.x t)) ∧
      (∃ (I : Type) (_ : Fintype I), HiddenPair I (noisy P.z t) (noisy P.y t)) ∧
      (∃ (I : Type) (_ : Fintype I), HiddenPair I (noisy P.x t) (noisy P.y t)) ∧
      ¬ (∃ (I : Type) (_ : Fintype I), HiddenTriple I (noisy P.z t) (noisy P.x t)
        (noisy P.y t))) ↔ 1 / Real.sqrt 3 < t ∧ t ≤ 1 / Real.sqrt 2 := by
  have hzy : (∃ (I : Type) (_ : Fintype I), HiddenPair I (noisy P.z t) (noisy P.y t)) ↔
      t ≤ 1 / Real.sqrt 2 := visibility_iff P.zyAxes ht
  have hxy : (∃ (I : Type) (_ : Fintype I), HiddenPair I (noisy P.x t) (noisy P.y t)) ↔
      t ≤ 1 / Real.sqrt 2 := visibility_iff P.xyAxes ht
  rw [visibility_iff P.toAxes ht, hzy, hxy, triple_visibility_iff P ht, not_le]
  exact ⟨fun h => ⟨h.2.2.2, h.1⟩, fun h => ⟨h.2, h.2, h.2, h.1⟩⟩

/-! ## D. Physical realization -/

/-- Three local channels on the same maximally entangled input realize the requested
blocks. Without the flags the best guess of a uniform setting succeeds one time in three. -/
lemma three_axis_experiment (P : Triad) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    ∃ L N R : CPTPMap Qubit Bool,
      L.fromMES.rightBlock = noisy P.z a ∧ N.fromMES.rightBlock = noisy P.x b ∧
      R.fromMES.rightBlock = noisy P.y c ∧
      ((∃ (I : Type) (_ : Fintype I),
        HiddenTriple I L.fromMES.rightBlock N.fromMES.rightBlock R.fromMES.rightBlock) ↔
        a ^ 2 + b ^ 2 + c ^ 2 ≤ 1) ∧
      ∀ (O : Type*) [Fintype O] (E : POVM O Qubit),
        (E.remoteChannel (MState.pure (Ket.MES Qubit)) (![L, N, R] : Fin 3 → CPTPMap Qubit Bool)
          (CPTPMap.id (dIn := Qubit))).optimalGuessProb = 1 / 3 := by
  obtain ⟨L, N, hl, hn, _, _⟩ := noisy_experiment.{0} P.toAxes ha hb
  obtain ⟨R, hr⟩ := (CPTPMap.exists_fromMES_iff (noisy P.y c)).mpr
    ⟨(noisy_positive P.zyAxes hc.1 hc.2).2, noisy_total P.y c⟩
  refine ⟨L, N, R, hl, hn, funext hr, ?_, ?_⟩
  · rw [hl, hn, funext hr, visibility_ball_iff]
  · intro O _ E
    rw [POVM.optimalGuessProb_remoteChannel]
    simp

end Steering
