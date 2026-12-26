/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.ThreeAxisSteering
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Module

/-!
# Minimum size of a three-setting hidden ensemble

Three nonzero orthogonal visibilities require at least four distinct positive-weight states.

## i. Overview

The sum and difference of the two blocks on each axis recover the identity and
the axis itself. All six blocks lie in the real span of the active hidden states.
The four recovered matrices are independent. The parity construction attains
this lower bound everywhere inside the visibility ball with all coordinates nonzero.

## ii. Key results

- `Steering.active_states_ge_four` also excludes padding by unused or duplicate states.
- `Steering.four_labels_necessary` applies to arbitrary stochastic responses.
- `Steering.least_hidden_labels` proves attainability and minimality together.

## iii. Table of contents

- A. Four independent directions
- B. Active hidden states
- C. Sharp label count

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

/-! ## A. Four independent directions -/

/-- The squared Bloch identity detects all three coefficients of a vanishing combination. -/
lemma axes_zero (P : Triad) {a b c : ℝ} (h : a • P.z + b • P.x + c • P.y = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have he : bloch P a b c = 1 := by
    rw [bloch, plane, add_assoc (1 : HermitianMat Qubit ℂ), add_assoc, h, add_zero]
  have htr := congrArg HermitianMat.trace (bloch_sq P a b c)
  rw [he, HermitianMat.one_pow] at htr
  simp only [HermitianMat.trace_add, HermitianMat.trace_smul, P.tz, P.tx, P.ty,
    HermitianMat.trace_one, Qubit, Fintype.card_fin, Nat.cast_ofNat] at htr
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]

/-- A qubit triad together with the identity gives four independent Hermitian matrices. -/
lemma triad_independent (P : Triad) :
    LinearIndependent ℝ ![(1 : HermitianMat Qubit ℂ), P.z, P.x, P.y] := by
  rw [Fintype.linearIndependent_iff]
  intro f h
  rw [Fin.sum_univ_four] at h
  change f 0 • (1 : HermitianMat Qubit ℂ) + f 1 • P.z + f 2 • P.x + f 3 • P.y = 0 at h
  have ht := congrArg HermitianMat.trace h
  simp only [HermitianMat.trace_add, HermitianMat.trace_smul, P.tz, P.tx, P.ty,
    HermitianMat.trace_one, HermitianMat.trace_zero, Qubit, Fintype.card_fin,
    Nat.cast_ofNat] at ht
  have h0 : f 0 = 0 := by linarith
  rw [h0, zero_smul, zero_add] at h
  obtain ⟨h1, h2, h3⟩ := axes_zero P h
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- A subspace containing both noisy blocks contains the identity and the visible axis. -/
lemma recover_axis (S : Submodule ℝ (HermitianMat Qubit ℂ)) (T : HermitianMat Qubit ℂ)
    {a : ℝ} (ha : a ≠ 0) (h : ∀ s, noisy T a s ∈ S) :
    (1 : HermitianMat Qubit ℂ) ∈ S ∧ T ∈ S := by
  constructor
  · have he : (2 : ℝ) • (noisy T a true + noisy T a false) = 1 := by
      simp [noisy, signedCoord]
      module
    exact he ▸ S.smul_mem (2 : ℝ) (S.add_mem (h true) (h false))
  · have he : (2 : ℝ) • (noisy T a true - noisy T a false) = a • T := by
      simp [noisy, signedCoord]
      module
    apply (S.smul_mem_iff ha).mp
    rw [← he]
    exact S.smul_mem _ (S.sub_mem (h true) (h false))

/-! ## B. Active hidden states -/

variable {I : Type*} [Fintype I]

/-- Matrix values with nonzero mass. Repeated labels with the same state count once. -/
def activeStates (e : MEnsemble Qubit I) : Set (HermitianMat Qubit ℂ) :=
  (fun i => (e.states i).M) '' {i | (e.distr i : ℝ) ≠ 0}

lemma response_mem_span (e : MEnsemble Qubit I) (r : I → ProbDistribution Bool) (s : Bool) :
    response e r s ∈ Submodule.span ℝ (activeStates e) := by
  unfold response
  apply Submodule.sum_mem
  intro i _
  by_cases hi : (e.distr i : ℝ) = 0
  · simp [mass, hi]
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)

/-- The dimension argument needs independence, even if the directions are not orthogonal. -/
lemma active_states_ge_four_of_independent (A B C : HermitianMat Qubit ℂ)
    (hind : LinearIndependent ℝ ![(1 : HermitianMat Qubit ℂ), A, B, C])
    {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (e : MEnsemble Qubit I) (r s t : I → ProbDistribution Bool)
    (hr : response e r = noisy A a) (hs : response e s = noisy B b)
    (ht : response e t = noisy C c) : 4 ≤ (activeStates e).ncard := by
  let S := Submodule.span ℝ (activeStates e)
  obtain ⟨hi, hz⟩ := recover_axis S A ha (by rw [← hr]; exact response_mem_span e r)
  have hx := (recover_axis S B hb (by rw [← hs]; exact response_mem_span e s)).2
  have hy := (recover_axis S C hc (by rw [← ht]; exact response_mem_span e t)).2
  have hf : (activeStates e).Finite := (Set.toFinite _).image _
  let := hf.fintype
  have hle : Submodule.span ℝ (Set.range ![(1 : HermitianMat Qubit ℂ), A, B, C]) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact hi
    · exact hz
    · exact hx
    · exact hy
  have hd := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hind, Fintype.card_fin] at hd
  exact hd.trans (finrank_span_le_ncard _ hf)

/-- Even a model with repeated labels needs four different states of positive weight. -/
lemma active_states_ge_four (P : Triad) {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (e : MEnsemble Qubit I) (r s t : I → ProbDistribution Bool)
    (hr : response e r = noisy P.z a) (hs : response e s = noisy P.x b)
    (ht : response e t = noisy P.y c) : 4 ≤ (activeStates e).ncard :=
  active_states_ge_four_of_independent P.z P.x P.y (triad_independent P) ha hb hc e r s t hr hs ht

/-! ## C. Sharp label count -/

/-- Nonzero contrast on all three axes requires at least four hidden labels. -/
lemma four_labels_necessary (P : Triad) {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : HiddenTriple I (noisy P.z a) (noisy P.x b) (noisy P.y c)) : 4 ≤ Fintype.card I := by
  obtain ⟨e, r, s, t, hr, hs, ht⟩ := h
  have hl := active_states_ge_four P ha hb hc e r s t hr hs ht
  unfold activeStates at hl
  calc
    _ ≤ _ := hl
    _ ≤ ({i | (e.distr i : ℝ) ≠ 0} : Set I).ncard := Set.ncard_image_le
    _ ≤ Nat.card I := Set.ncard_le_card _
    _ = _ := Nat.card_eq_fintype_card

/-- The parity model is optimal throughout the feasible region away from zero coordinates. -/
lemma least_hidden_labels (P : Triad) {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a ^ 2 + b ^ 2 + c ^ 2 ≤ 1) :
    IsLeast {n : ℕ | ∃ (J : Type) (_ : Fintype J), Fintype.card J = n ∧
      HiddenTriple J (noisy P.z a) (noisy P.x b) (noisy P.y c)} 4 := by
  refine ⟨⟨Bool × Bool, inferInstance, by simp, parity_model P h⟩, ?_⟩
  rintro n ⟨J, inst, rfl, model⟩
  exact four_labels_necessary P ha hb hc model

end Steering
