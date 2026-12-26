/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringResponses
import Mathlib.Tactic.Module

/-!
# The tetrahedron formula for four-label collapse

Four scalar radius tests replace all hidden state and matrix positivity variables.

## i. Overview

For spanning settings the response columns form a tetrahedron in the signed cube.
The first column of the inverse gives the barycentric weights of the origin. The
other columns give the four directions of the hidden blocks. Positivity bounds
the visibility by the ratio of weight to Bloch radius for each row separately.

## ii. Key results

- `Steering.block_radius_iff` reduces positivity to a scalar comparison.
- `Steering.tetrahedron_iff` proves the four-label test at positive visibility.

## iii. Table of contents

- A. Positive blocks
- B. Tetrahedron radii
- C. Exact representation

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

variable {A B C T : HermitianMat Qubit ℂ} {p t : ℝ}
    {M N : Matrix (Fin 4) (Fin 4) ℝ}

/-! ## A. Positive blocks -/

lemma radial_smul (ht : 0 ≤ t) (T : HermitianMat Qubit ℂ) :
    radial (t • T) = t * radial T := by
  rw [radial, radial, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, mul_div_assoc]

lemma block_radius_iff (h : T.trace = 0) :
    0 ≤ p • (1 : HermitianMat Qubit ℂ) + T ↔ radial T ≤ p := by
  constructor
  · intro hp
    have he := HermitianMat.le_trace_smul_one hp
    rw [HermitianMat.trace_add, HermitianMat.trace_smul, HermitianMat.trace_one, h, add_zero] at he
    simp only [Qubit, Fintype.card_fin, Nat.cast_ofNat] at he
    refine radial_le ⟨hp, ?_⟩
    exact (sub_nonneg.mpr he).trans_eq (by module)
  · exact (radial_length h).shift_le

lemma target_independent (hi : LinearIndependent ℝ ![(1 : HermitianMat Qubit ℂ), A, B, C])
    (ht : 0 < t) :
    LinearIndependent ℝ ![(1 : HermitianMat Qubit ℂ), t • A, t • B, t • C] := by
  rw [Fintype.linearIndependent_iff] at hi ⊢
  intro f h
  have he := hi ![f 0, f 1 * t, f 2 * t, f 3 * t] (by
    rw [Fin.sum_univ_four] at h ⊢
    change f 0 • (1 : HermitianMat Qubit ℂ) + f 1 • (t • A) + f 2 • (t • B) +
      f 3 • (t • C) = 0 at h
    rw [← mul_smul, ← mul_smul, ← mul_smul] at h
    exact h)
  intro i
  fin_cases i
  · exact he 0
  · exact (mul_eq_zero.mp (show f 1 * t = 0 from he 1)).resolve_right ht.ne'
  · exact (mul_eq_zero.mp (show f 2 * t = 0 from he 2)).resolve_right ht.ne'
  · exact (mul_eq_zero.mp (show f 3 * t = 0 from he 3)).resolve_right ht.ne'

/-! ## B. Tetrahedron radii -/

/-- The columns of `M` encode a tetrahedron in the signed cube containing the origin.
The inverse `N` is included so that the constraints are polynomial. -/
def CubeSimplex (M N : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ResponseCube M ∧ M * N = 1 ∧ N * M = 1 ∧ ∀ i, 0 ≤ N i 0

/-- Observable obtained from the linear part of one barycentric coordinate. -/
def rowVector (N : Matrix (Fin 4) (Fin 4) ℝ) (A B C : HermitianMat Qubit ℂ)
    (i : Fin 4) : HermitianMat Qubit ℂ :=
  N i 1 • A + N i 2 • B + N i 3 • C

/-- A zero vector places no constraint and all rows are capped at full visibility. -/
def rowLimit (p r : ℝ) : ℝ := if 0 < r then min 1 (p / r) else 1

/-- Minimum of the four scalar tests for this tetrahedron. -/
def tetraVisibility (N : Matrix (Fin 4) (Fin 4) ℝ) (A B C : HermitianMat Qubit ℂ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i =>
    rowLimit (N i 0) (radial (rowVector N A B C i))

lemma rowLimit_iff {r : ℝ} (hp : 0 ≤ p) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t ≤ rowLimit p r ↔ t * r ≤ p := by
  unfold rowLimit
  split
  · rename_i hr
    rw [le_min_iff, and_iff_right ht.2, le_div_iff₀ hr]
  · rename_i hr
    exact iff_of_true ht.2 ((mul_nonpos_of_nonneg_of_nonpos ht.1 (le_of_not_gt hr)).trans hp)

lemma inverse_block (N : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 4)
    (ha : A.trace = 0) (hb : B.trace = 0) (hc : C.trace = 0) (ht : 0 ≤ t) :
    0 ≤ mixFour N ![1, t • A, t • B, t • C] i ↔
      t * radial (rowVector N A B C i) ≤ N i 0 := by
  have he : (t • rowVector N A B C i).trace = 0 := by
    simp [rowVector, HermitianMat.trace_smul, HermitianMat.trace_add, ha, hb, hc]
  rw [← radial_smul ht, ← block_radius_iff he]
  have hm : mixFour N ![1, t • A, t • B, t • C] i =
      N i 0 • (1 : HermitianMat Qubit ℂ) + t • rowVector N A B C i := by
    simp [mixFour, Fin.sum_univ_four, rowVector]
    module
  rw [hm]

/-! ## C. Exact representation -/

lemma tetra_model (ha : A.trace = 0) (hb : B.trace = 0) (hc : C.trace = 0)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : CubeSimplex M N) (hv : t ≤ tetraVisibility N A B C) :
    FitsLabels (t • A) (t • B) (t • C) 4 := by
  rw [tetraVisibility, Finset.le_inf'_iff] at hv
  refine four_response_iff.mpr ⟨M, mixFour N ![1, t • A, t • B, t • C], hs.1, ?_, ?_⟩
  · intro i
    exact (inverse_block N i ha hb hc ht.1).mpr
      ((rowLimit_iff (hs.2.2.2 i) ht).mp (hv i (Finset.mem_univ i)))
  · rw [← mix_mul, hs.2.1, mix_one]

lemma tetrahedron_iff (ha : A.trace = 0) (hb : B.trace = 0) (hc : C.trace = 0)
    (hi : LinearIndependent ℝ ![(1 : HermitianMat Qubit ℂ), A, B, C])
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    FitsLabels (t • A) (t • B) (t • C) 4 ↔
      ∃ M N, CubeSimplex M N ∧ t ≤ tetraVisibility N A B C := by
  constructor
  · intro hf
    obtain ⟨M, H, hm, hp, he⟩ := four_response_iff.mp hf
    have hu := mix_unit M H (by rw [he]; exact target_independent hi ht.1)
    have hl := M.nonsing_inv_mul hu
    have hr := M.mul_nonsing_inv hu
    have hh (i : Fin 4) : t * radial (rowVector M⁻¹ A B C i) ≤ M⁻¹ i 0 := by
      apply (inverse_block M⁻¹ i ha hb hc ht.1.le).mp
      rw [← he, ← mix_mul, hl, mix_one]
      exact hp i
    have hn (i : Fin 4) : 0 ≤ M⁻¹ i 0 :=
      (mul_nonneg ht.1.le (by unfold radial; positivity)).trans (hh i)
    refine ⟨M, M⁻¹, ⟨hm, hr, hl, hn⟩, ?_⟩
    rw [tetraVisibility, Finset.le_inf'_iff]
    exact fun i _ => (rowLimit_iff (hn i) ⟨ht.1.le, ht.2⟩).mpr (hh i)
  · rintro ⟨M, N, hs, hv⟩
    exact tetra_model ha hb hc ⟨ht.1.le, ht.2⟩ hs hv

end Steering
