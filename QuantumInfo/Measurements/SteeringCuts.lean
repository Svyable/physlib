/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringNoiseWitness
import Mathlib.Tactic.Module

/-!
# A dual containment test for four hidden labels

Every direction of the Bloch ellipsoid must be covered by one of four response columns.

## i. Overview

Test a proposed four-column response matrix against all linear functionals on
the response cube. Positivity of the four hidden blocks gives necessity.
When the observables span three directions, the cuts force invertibility and
testing just the inverse rows recovers positivity. This formulation is stable
under small changes of the response columns.

## ii. Key results

- `Steering.model_cuts` extracts the directional inequalities.
- `Steering.cuts_simplex` turns the inequalities back into a feasible tetrahedron.

## iii. Table of contents

- A. Directional inequalities
- B. Invertibility
- C. Recovery of hidden blocks

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

variable {A B C : HermitianMat Qubit ℂ} {M : Matrix (Fin 4) (Fin 4) ℝ} {t : ℝ}

/-! ## A. Directional inequalities -/

/-- Project a signed response column onto a direction. -/
def projection3 (M : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 4) (x y z : ℝ) : ℝ :=
  x * M 1 i + y * M 2 i + z * M 3 i

/-- The response tetrahedron contains the ellipsoid at visibility `t`.
The test uses the lower support value, which also gives the upper one by negation. -/
def PassesCuts (A B C : HermitianMat Qubit ℂ) (t : ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ x y z : ℝ, ∃ i, projection3 M i x y z ≤ -(t * radial (x • A + y • B + z • C))

lemma positive_cut (H : Fin 4 → HermitianMat Qubit ℂ) (hm : ResponseCube M)
    (hp : ∀ i, 0 ≤ H i) (he : mixFour M H = ![1, t • A, t • B, t • C])
    (a x y z : ℝ) (h : ∀ i, 0 ≤ a + projection3 M i x y z) :
    0 ≤ a • (1 : HermitianMat Qubit ℂ) + t • (x • A + y • B + z • C) := by
  have h0 : mixFour M H 0 = 1 := congrFun he 0
  have h1 : mixFour M H 1 = t • A := congrFun he 1
  have h2 : mixFour M H 2 = t • B := congrFun he 2
  have h3 : mixFour M H 3 = t • C := congrFun he 3
  calc
    0 ≤ ∑ i, (a + projection3 M i x y z) • H i :=
      Finset.sum_nonneg fun i _ => smul_nonneg (h i) (hp i)
    _ = a • mixFour M H 0 + x • mixFour M H 1 + y • mixFour M H 2 + z • mixFour M H 3 := by
      simp only [mixFour, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hm.1, projection3]
      module
    _ = _ := by rw [h0, h1, h2, h3]; module

lemma model_cuts (ha : A.trace = 0) (hb : B.trace = 0) (hc : C.trace = 0) (ht : 0 ≤ t)
    (hf : FitsLabels (t • A) (t • B) (t • C) 4) :
    ∃ M, ResponseCube M ∧ PassesCuts A B C t M := by
  obtain ⟨M, H, hm, hp, he⟩ := four_response_iff.mp hf
  refine ⟨M, hm, fun x y z => ?_⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ
    (fun j => projection3 M j x y z) Finset.univ_nonempty
  have h := positive_cut H hm hp he (-(projection3 M i x y z)) x y z
    (fun j => by linarith [hi j (Finset.mem_univ j)])
  have hz : (t • (x • A + y • B + z • C)).trace = 0 := by
    simp [HermitianMat.trace_add, HermitianMat.trace_smul, ha, hb, hc]
  rw [block_radius_iff hz, radial_smul ht] at h
  exact ⟨i, by linarith⟩

/-! ## B. Invertibility -/

/-- The reciprocal inradius in the sup norm. Any larger constant works as well. -/
def WidthBound (A B C : HermitianMat Qubit ℂ) (K : ℝ) : Prop :=
  ∀ x y z : ℝ, |x| + |y| + |z| ≤ K * radial (x • A + y • B + z • C)

lemma cut_offset (h : PassesCuts A B C t M) {a x y z : ℝ}
    (hp : ∀ i, 0 ≤ a + projection3 M i x y z) :
    t * radial (x • A + y • B + z • C) ≤ a := by
  obtain ⟨i, hi⟩ := h x y z
  linarith [hp i]

lemma cuts_det {K : ℝ} (hw : WidthBound A B C K) (ht : 0 < t) (hm : ResponseCube M)
    (h : PassesCuts A B C t M) : IsUnit M.det := by
  apply M.isUnit_iff_isUnit_det.mp
  apply Matrix.linearIndependent_row_iff_isUnit.mp
  rw [Fintype.linearIndependent_iff]
  intro f hf
  have he (i : Fin 4) : f 0 + projection3 M i (f 1) (f 2) (f 3) = 0 := by
    have hh := congrFun hf i
    simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.row_apply, hm.1, mul_one, Pi.zero_apply] at hh
    unfold projection3
    linarith
  have hv := cut_offset h (fun i => (he i).ge)
  have hu : t * radial ((-f 1) • A + (-f 2) • B + (-f 3) • C) ≤ -f 0 := by
    apply cut_offset h
    intro i
    specialize he i
    unfold projection3 at *
    linarith
  have hn : 0 ≤ -f 0 := le_trans (by unfold radial; positivity) hu
  have hr : radial (f 1 • A + f 2 • B + f 3 • C) = 0 := by
    apply le_antisymm _ (by unfold radial; positivity)
    exact nonpos_of_mul_nonpos_right (hv.trans (by linarith)) ht
  have hl := hw (f 1) (f 2) (f 3)
  rw [hr, mul_zero] at hl
  rw [hr, mul_zero] at hv
  intro j
  fin_cases j
  · change f 0 = 0
    linarith
  · change f 1 = 0
    exact abs_nonpos_iff.mp (by linarith [abs_nonneg (f 2), abs_nonneg (f 3)])
  · change f 2 = 0
    exact abs_nonpos_iff.mp (by linarith [abs_nonneg (f 1), abs_nonneg (f 3)])
  · change f 3 = 0
    exact abs_nonpos_iff.mp (by linarith [abs_nonneg (f 1), abs_nonneg (f 2)])

/-! ## C. Recovery of hidden blocks -/

lemma cuts_simplex {K : ℝ} (hw : WidthBound A B C K) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hm : ResponseCube M) (h : PassesCuts A B C t M) :
    CubeSimplex M M⁻¹ ∧ t ≤ tetraVisibility M⁻¹ A B C := by
  have hd := cuts_det hw ht.1 hm h
  have hl := M.nonsing_inv_mul hd
  have hc (i : Fin 4) : t * radial (rowVector M⁻¹ A B C i) ≤ M⁻¹ i 0 := by
    unfold rowVector
    apply cut_offset h
    intro j
    have he := congrArg (fun N : Matrix (Fin 4) (Fin 4) ℝ => N i j) hl
    simp only [Matrix.mul_apply, Fin.sum_univ_four, hm.1, mul_one, Matrix.one_apply] at he
    unfold projection3
    split at he <;> linarith
  have hn (i : Fin 4) : 0 ≤ M⁻¹ i 0 :=
    (mul_nonneg ht.1.le (by unfold radial; positivity)).trans (hc i)
  refine ⟨⟨hm, M.mul_nonsing_inv hd, hl, hn⟩, ?_⟩
  rw [tetraVisibility, Finset.le_inf'_iff]
  exact fun i _ => (rowLimit_iff (hn i) ⟨ht.1.le, ht.2⟩).mpr (hc i)

end Steering
