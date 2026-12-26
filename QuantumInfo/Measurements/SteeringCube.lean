/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.JointSteering

/-!
# Joint blocks for three binary settings

Any finite hidden ensemble for three binary settings can be replaced by eight labels.

## i. Overview

Couple the three responses independently given the hidden state. This gives a positive
matrix at every vertex of a cube. In the reverse direction use the traces as probabilities
and normalize each vertex separately, including a default state for zero mass.

## ii. Key results

- `Steering.cube_of_hidden` constructs the eight positive blocks.
- `Steering.hidden_of_cube` replaces randomized reports by three deterministic bits.

## iii. Table of contents

- A. Coupling three reports
- B. The eight-label model

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

variable {B C D : Bool → HermitianMat Qubit ℂ}

/-! ## A. Coupling three reports -/

/-- Each face sums to the subnormalized state for the corresponding report. -/
def JointCube (B C D : Bool → HermitianMat Qubit ℂ) : Prop :=
  ∃ J : Bool → Bool → Bool → HermitianMat Qubit ℂ,
    (∀ i j k, 0 ≤ J i j k) ∧
    (∀ i, J i true true + J i true false + (J i false true + J i false false) = B i) ∧
    (∀ j, J true j true + J true j false + (J false j true + J false j false) = C j) ∧
    (∀ k, J true true k + J true false k + (J false true k + J false false k) = D k)

lemma cube_of_hidden {I : Type*} [Fintype I] (h : HiddenTriple I B C D) : JointCube B C D := by
  obtain ⟨e, r, s, t, rfl, rfl, rfl⟩ := h
  have hn (p : ProbDistribution Bool) : (p true : ℝ) + (p false : ℝ) = 1 := by
    simpa using p.normalized
  refine ⟨fun i j k => ∑ l,
    (mass e r l i * (s l j : ℝ) * (t l k : ℝ)) • (e.states l).M, ?_, ?_, ?_, ?_⟩
  · intro i j k
    exact Finset.sum_nonneg fun l _ => smul_nonneg
      (mul_nonneg (mul_nonneg (mass_nonneg e r l i) (s l j).2.1) (t l k).2.1) (e.states l).nonneg
  · intro i
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [← add_smul, ← mul_add, hn, mul_one]
  · intro j
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [mass, ← add_smul, ← mul_add, hn, mul_one, ← add_mul]
  · intro k
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [mass, ← add_smul, ← add_mul, ← mul_add, hn, mul_one]

/-! ## B. The eight-label model -/

lemma hidden_of_cube (h : JointCube B C D) (ht : (B true + B false).trace = 1) :
    HiddenTriple (Bool × Bool × Bool) B C D := by
  obtain ⟨J, hj, hr, hs, hu⟩ := h
  let w : Bool × Bool × Bool → ℝ := fun l => (J l.1 l.2.1 l.2.2).trace
  have hw : ∑ l, w l = 1 := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, w, ← HermitianMat.trace_add, hr, ht]
  let e : MEnsemble Qubit (Bool × Bool × Bool) :=
    ⟨fun l => blockState (J l.1 l.2.1 l.2.2) (hj _ _ _),
      ProbDistribution.mk' w (fun l => HermitianMat.trace_nonneg (hj l.1 l.2.1 l.2.2)) hw⟩
  have hm (f : Bool × Bool × Bool → Bool) (l : Bool × Bool × Bool) (b : Bool) :
      mass e (bitLaw f) l b • (e.states l).M = if f l = b then J l.1 l.2.1 l.2.2 else 0 := by
    change ((J l.1 l.2.1 l.2.2).trace * (ProbDistribution.constant (f l) b : ℝ)) •
      (blockState (J l.1 l.2.1 l.2.2) (hj _ _ _)).M = _
    rw [ProbDistribution.constant_def']
    split <;> simp [blockState_spec]
  refine ⟨e, bitLaw Prod.fst, bitLaw (fun l => l.2.1), bitLaw (fun l => l.2.2), ?_, ?_, ?_⟩
  · funext i
    simp only [response, hm, Fintype.sum_prod_type, Fintype.sum_bool]
    cases i <;> simp [hr]
  · funext j
    simp only [response, hm, Fintype.sum_prod_type, Fintype.sum_bool]
    cases j <;> simp [hs]
  · funext k
    simp only [response, hm, Fintype.sum_prod_type, Fintype.sum_bool]
    cases k <;> simp [hu]

end Steering
