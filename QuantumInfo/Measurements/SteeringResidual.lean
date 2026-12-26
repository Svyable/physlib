/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringStaircase

/-!
# Repairing imperfect qubit steering certificates

Small coordinate errors in three response laws can be absorbed by a loss of visibility.

## i. Overview

A parent is recorded by four scalar lists of subnormalized Bloch coordinates.
For the oblique triple, testing the same parent against arbitrary linear functionals
turns a bound on twelve scalar residuals into exact stochastic coverage.
The repair preserves the parent and the number of labels.

## ii. Key results

- `Steering.repair_fit` gives a uniform loss bound for every label count.
- `Steering.repair_bound` bounds critical visibility from below by a finite certificate.

## iii. Table of contents

- A. Scalar certificates
- B. Support error
- C. Repair

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

variable {k : ℕ} {v ε : ℝ}

/-! ## A. Scalar certificates -/

/-- Weights and weighted Bloch coordinates in triad order. -/
structure BlochList (k : ℕ) where
  p : Fin k → ℝ
  x : Fin k → ℝ
  y : Fin k → ℝ
  z : Fin k → ℝ

/-- Scalar positivity and the maximally mixed unconditional state. -/
def Balanced (L : BlochList k) : Prop :=
  (∀ i, 0 ≤ L.p i ∧ L.x i ^ 2 + L.y i ^ 2 + L.z i ^ 2 ≤ L.p i ^ 2) ∧
  ∑ i, L.p i = 1 ∧ ∑ i, L.x i = 0 ∧ ∑ i, L.y i = 0 ∧ ∑ i, L.z i = 0

/-- Pair one list with a stochastic bias. -/
def momentSum (r x : Fin k → ℝ) : ℝ := ∑ i, r i * x i

/-- Four independently checked residuals of a binary report. -/
def RowFit (L : BlochList k) (r : Fin k → ℝ) (ε a b c : ℝ) : Prop :=
  (∀ i, |r i| ≤ 1) ∧ |momentSum r L.p| ≤ ε ∧ |momentSum r L.x - a| ≤ ε ∧
    |momentSum r L.y - b| ≤ ε ∧ |momentSum r L.z - c| ≤ ε

/-- The three target rows at visibility `v`, allowing error `ε` per coordinate. -/
def TrialFit (L : BlochList k) (r s t : Fin k → ℝ) (v ε : ℝ) : Prop :=
  Balanced L ∧ RowFit L r ε (v * (2/3)) (v * (2/3 * -(1/4))) (v * (1/3 * -(1/4))) ∧
    RowFit L s ε (v * (2/3 * -(1/4))) (v * (2/3)) (v * (1/3 * -(1/4))) ∧
    RowFit L t ε (v * (2/3 * -(1/4))) (v * (2/3 * -(1/4))) (v * (1/3))

/-- Positive generators associated with a balanced scalar list. -/
def listBlocks (P : Triad) (L : BlochList k) (i : Fin k) : HermitianMat Qubit ℂ :=
  (1/2 : ℝ) • (L.p i • (1 : HermitianMat Qubit ℂ) + axisVector P (L.x i) (L.y i) (L.z i))

variable {L : BlochList k} {r s t : Fin k → ℝ}

lemma list_parent (P : Triad) (h : Balanced L) : listBlocks P L ∈ parentSet k := by
  obtain ⟨hp, hu, hx, hy, hz⟩ := h
  constructor
  · intro i
    apply smul_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)
    apply (block_radius_iff (axis_trace P _ _ _)).mpr
    apply (sq_le_sq₀ (by unfold radial; positivity) (hp i).1).mp
    rw [axis_radial_sq]
    exact (hp i).2
  · simp only [listBlocks, axisVector, ← Finset.smul_sum, Finset.sum_add_distrib,
      ← Finset.sum_smul, hu, hx, hy, hz, one_smul, zero_smul, add_zero]
    simp [CPTPMap.uniform_matrix, Qubit]

/-! ## B. Support error -/

lemma signed_budget (P : Triad) (L : BlochList k) (hr : ∀ i, |r i| ≤ 1)
    (f : HermitianMat Qubit ℂ →L[ℝ] ℝ) :
    |momentSum r L.p * f 1 + momentSum r L.x * f P.z + momentSum r L.y * f P.x +
      momentSum r L.z * f P.y| ≤ budget (listBlocks P L) f := by
  simp only [budget, momentSum, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have he : r i * L.p i * f 1 + r i * L.x i * f P.z + r i * L.y i * f P.x +
      r i * L.z i * f P.y = 2 * r i * f (listBlocks P L i) := by
    simp only [listBlocks, axisVector, map_smul, map_add, smul_eq_mul]
    ring
  rw [he, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_right (by linarith [hr i]) (abs_nonneg _)

lemma row_budget (P : Triad) {a b c : ℝ} (h : RowFit L r ε (v*a) (v*b) (v*c))
    (f : HermitianMat Qubit ℂ →L[ℝ] ℝ) :
    v * |f (axisVector P a b c)| ≤ budget (listBlocks P L) f +
      ε * (|f 1| + |f P.z| + |f P.x| + |f P.y|) := by
  obtain ⟨hr, hp, hx, hy, hz⟩ := h
  have h₀ := signed_budget P L hr f
  have aux (x y : ℝ) (h : |x| ≤ ε) : |x*y| ≤ ε * |y| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  have h₁ := (abs_add_le _ _).trans (add_le_add (aux _ (f 1) hp) (aux _ (f P.z) hx))
  have h₂ := (abs_add_le _ _).trans (add_le_add h₁ (aux _ (f P.x) hy))
  have h₃ := (abs_add_le _ _).trans (add_le_add h₂ (aux _ (f P.y) hz))
  have h₄ := (abs_sub _ _).trans (add_le_add h₀ h₃)
  refine (mul_le_mul_of_nonneg_right (le_abs_self v) (abs_nonneg _)).trans ?_
  rw [← abs_mul]
  simp only [axisVector, map_add, map_smul, smul_eq_mul]
  ring_nf at h₄ ⊢
  exact h₄

lemma triad_cost (P : Triad) (f : HermitianMat Qubit ℂ →L[ℝ] ℝ) {d : ℝ}
    (ha : |f (testA P)| ≤ d) (hb : |f (testB P)| ≤ d) (hc : |f (testC P)| ≤ d) :
    |f P.z| + |f P.x| + |f P.y| ≤ 12 * d := by
  simp only [testA, testB, testC, axisVector, map_add, map_smul, smul_eq_mul, abs_le]
    at ha hb hc
  have hz : |f P.z| ≤ 3*d := by rw [abs_le]; constructor <;> linarith
  have hx : |f P.x| ≤ 3*d := by rw [abs_le]; constructor <;> linarith
  have hy : |f P.y| ≤ 6*d := by rw [abs_le]; constructor <;> linarith
  linarith

/-! ## C. Repair -/

lemma identity_budget {G : Fin k → HermitianMat Qubit ℂ} (hg : G ∈ parentSet k)
    (f : HermitianMat Qubit ℂ →L[ℝ] ℝ) : |f 1| ≤ budget G f := by
  have he := Finset.abs_sum_le_sum_abs (fun i => f (G i)) Finset.univ
  rw [← map_sum, hg.2, CPTPMap.uniform_matrix, map_smul, smul_eq_mul, abs_mul] at he
  norm_num [Qubit] at he
  unfold budget
  linarith

/-- Keep the parent and refit the responses, losing at most thirteen times the residual. -/
lemma repair_fit (P : Triad) (h : TrialFit L r s t v ε) (he : 0 ≤ ε) (hv : v ≤ 1)
    (hu : 0 ≤ v - 13*ε) :
    FitsLabels ((v - 13*ε) • testA P) ((v - 13*ε) • testB P) ((v - 13*ε) • testC P) k := by
  have hg := list_parent P h.1
  refine (fits_support hu).mpr ⟨_, hg, fun f => ?_⟩
  let d := max |f (testA P)| (max |f (testB P)| |f (testC P)|)
  have ha : |f (testA P)| ≤ d := le_max_left _ _
  have hb : |f (testB P)| ≤ d := le_max_of_le_right (le_max_left _ _)
  have hc : |f (testC P)| ≤ d := le_max_of_le_right (le_max_right _ _)
  have hd : 0 ≤ d := (abs_nonneg _).trans ha
  have hm : demand (testA P) (testB P) (testC P) f ≤ d :=
    max_le ((le_abs_self _).trans ha)
      (max_le ((le_abs_self _).trans hb) ((le_abs_self _).trans hc))
  refine (mul_le_mul_of_nonneg_left hm hu).trans ?_
  rcases le_total d |f 1| with h1 | h1
  · exact (mul_le_of_le_one_left hd (by linarith)).trans (h1.trans (identity_budget hg f))
  have hq : v * d ≤ budget (listBlocks P L) f +
      ε * (|f 1| + |f P.z| + |f P.x| + |f P.y|) := by
    unfold d
    have hv' : 0 ≤ v := by linarith
    rw [mul_max_of_nonneg _ _ hv', mul_max_of_nonneg _ _ hv']
    exact max_le (row_budget P h.2.1 f)
      (max_le (row_budget P h.2.2.1 f) (row_budget P h.2.2.2 f))
  have hw : |f 1| + |f P.z| + |f P.x| + |f P.y| ≤ 13*d := by
    linarith only [h1, triad_cost P f ha hb hc]
  linarith only [hq, mul_le_mul_of_nonneg_left hw he]

lemma repair_bound (P : Triad) (hk : 0 < k) (h : TrialFit L r s t v ε) (he : 0 ≤ ε)
    (hv : v ≤ 1) : v - 13*ε ≤ criticalVisibility k (testA P) (testB P) (testC P) := by
  rcases le_total (v - 13*ε) 0 with hu | hu
  · exact hu.trans (critical_bounds hk _ _ _).1
  exact (label_visibility_iff hk ⟨hu, by linarith⟩).mp (repair_fit P h he hv hu)

end Steering
