/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringCenter
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Support inequalities for a steering ensemble

The sum of positive parts eliminates all three stochastic response laws.

## i. Overview

A fixed list of positive blocks generates a zonotope by adding the segments from zero
to each block. Its support function is the sum of the positive parts of the pairings.
Separation of a point from a compact convex set proves the converse. Normalize each
block by its trace to reconstruct the hidden states, allowing zero blocks.

## ii. Key results

- `Steering.covered_iff` gives the geometric membership test.
- `Steering.cover_iff_hidden` proves the criterion at a fixed label type.

## iii. Table of contents

- A. Separation
- B. Response probabilities
- C. Fixed cardinality

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

/-! ## A. Separation -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type} [Fintype I]

/-- Support inequalities for the sum of the segments from zero to the generators. -/
def Covered (G : I → E) (X : E) : Prop :=
  ∀ f : E →L[ℝ] ℝ, f X ≤ ∑ i, max (f (G i)) 0

lemma covered_iff (G : I → E) (X : E) :
    Covered G X ↔ ∃ t : I → ℝ, t ∈ Set.Icc 0 1 ∧ ∑ i, t i • G i = X := by
  let L : (I → ℝ) →ₗ[ℝ] E :=
    { toFun := fun t => ∑ i, t i • G i
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum, smul_smul] }
  constructor
  · intro h
    change X ∈ L '' Set.Icc 0 1
    by_contra hn
    obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point
      ((convex_Icc (0 : I → ℝ) 1).linear_image L)
      (isCompact_Icc.image L.continuous_of_finiteDimensional).isClosed hn
    let t : I → ℝ := fun i => if 0 ≤ f (G i) then 1 else 0
    have ht : t ∈ Set.Icc 0 1 := by
      constructor <;> intro i <;> simp only [t, Pi.zero_apply, Pi.one_apply] <;> split <;> norm_num
    have he : f (L t) = ∑ i, max (f (G i)) 0 := by
      change f (∑ i, t i • G i) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [map_smul, smul_eq_mul, t]
      split
      · rename_i hi
        rw [one_mul, max_eq_left hi]
      · rename_i hi
        rw [zero_mul, max_eq_right (le_of_not_ge hi)]
    exact (hf _ ⟨t, ht, rfl⟩).not_ge (hu.le.trans ((h f).trans he.ge))
  · rintro ⟨t, ht, rfl⟩ f
    rw [map_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    have h0 : 0 ≤ t i := ht.1 i
    have h1 : t i ≤ 1 := ht.2 i
    rcases le_total 0 (f (G i)) with hp | hn
    · exact (mul_le_of_le_one_left hp h1).trans (le_max_left _ _)
    · exact (mul_nonpos_of_nonneg_of_nonpos h0 hn).trans (le_max_right _ _)

/-! ## B. Response probabilities -/

/-- The contribution of one hidden label before sorting the reports. -/
def generatorBlock (e : MEnsemble Qubit I) (i : I) : HermitianMat Qubit ℂ :=
  (e.distr i : ℝ) • (e.states i).M

lemma response_as_sum (e : MEnsemble Qubit I) (r : I → ProbDistribution Bool) (b : Bool) :
    response e r b = ∑ i, (r i b : ℝ) • generatorBlock e i := by
  unfold response
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [generatorBlock, smul_smul, mass, mul_comm]

lemma response_total (e : MEnsemble Qubit I) (r : I → ProbDistribution Bool) :
    response e r true + response e r false = ∑ i, generatorBlock e i := by
  rw [response_as_sum, response_as_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (r i true : ℝ) + (r i false : ℝ) = 1 := by simpa using (r i).normalized
  rw [← add_smul, h, one_smul]

lemma response_covered (e : MEnsemble Qubit I) (r : I → ProbDistribution Bool) :
    Covered (generatorBlock e) (response e r true) := by
  exact (covered_iff _ _).mpr ⟨fun i => (r i true : ℝ),
    ⟨fun i => (r i true).2.1, fun i => (r i true).2.2⟩, (response_as_sum e r true).symm⟩

lemma response_of_cover (e : MEnsemble Qubit I) (A : HermitianMat Qubit ℂ)
    (ht : ∑ i, generatorBlock e i = (MState.uniform : MState Qubit).M)
    (h : Covered (generatorBlock e) (noisy A 1 true)) :
    ∃ r : I → ProbDistribution Bool, response e r = noisy A 1 := by
  obtain ⟨t, ht', he⟩ := (covered_iff _ _).mp h
  let r : I → ProbDistribution Bool := fun i =>
    ProbDistribution.mk' (fun b => if b then t i else 1 - t i)
      (by intro b; cases b; exact sub_nonneg.mpr (ht'.2 i); exact ht'.1 i)
      (by rw [Fintype.sum_bool]; simp)
  have hr : response e r true = noisy A 1 true := by rw [response_as_sum]; exact he
  refine ⟨r, ?_⟩
  funext b
  cases b
  · have hs := (response_total e r).trans (ht.trans (noisy_total A 1).symm)
    rw [Fintype.sum_bool, hr] at hs
    exact add_left_cancel hs
  · exact hr

/-! ## C. Fixed cardinality -/

/-- A common zonotope with specified generators covers all three positive reports. -/
def GeneratorCover (G : I → HermitianMat Qubit ℂ) (A B C : HermitianMat Qubit ℂ) : Prop :=
  (∀ i, 0 ≤ G i) ∧ (∑ i, G i) = (MState.uniform : MState Qubit).M ∧
    Covered G (noisy A 1 true) ∧ Covered G (noisy B 1 true) ∧ Covered G (noisy C 1 true)

lemma cover_iff_hidden (A B C : HermitianMat Qubit ℂ) :
    (∃ G : I → HermitianMat Qubit ℂ, GeneratorCover G A B C) ↔
      HiddenTriple I (noisy A 1) (noisy B 1) (noisy C 1) := by
  constructor
  · rintro ⟨G, hg, ht, ha, hb, hc⟩
    have hw : ∑ i, (G i).trace = 1 := by
      rw [← HermitianMat.trace_sum, ht, MState.tr]
    let e : MEnsemble Qubit I := ⟨fun i => blockState (G i) (hg i),
      ProbDistribution.mk' (fun i => (G i).trace) (fun i => HermitianMat.trace_nonneg (hg i)) hw⟩
    have he : generatorBlock e = G := funext fun i => blockState_spec (G i) (hg i)
    rw [← he] at ht ha hb hc
    obtain ⟨r, hr⟩ := response_of_cover e A ht ha
    obtain ⟨s, hs⟩ := response_of_cover e B ht hb
    obtain ⟨t, hu⟩ := response_of_cover e C ht hc
    exact ⟨e, r, s, t, hr, hs, hu⟩
  · rintro ⟨e, r, s, t, hr, hs, ht⟩
    refine ⟨generatorBlock e, fun i => smul_nonneg (e.distr i).2.1 (e.states i).nonneg,
      ?_, ?_, ?_, ?_⟩
    · rw [← response_total e r, hr, ← Fintype.sum_bool (noisy A 1), noisy_total]
    · rw [← hr]; exact response_covered e r
    · rw [← hs]; exact response_covered e s
    · rw [← ht]; exact response_covered e t

end Steering
