/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Bondi.SkyAmplitude
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Sky directions and orthonormal frames

Show that the frame description covers the whole unit sphere.

## i. Overview

The columns of a sky frame give the direction and two tangent axes.
The polynomial formulation imposes row orthogonality. For a square matrix
this also gives column orthogonality, so the direction has unit length.
A Householder reflection supplies a frame above each direction. The choice
is pointwise and need not give a continuous global tangent basis.

## ii. Key results

- `direction` projects an orthonormal frame to the unit sphere.
- `direction_surjective` supplies a frame over every sky position.

## iii. Table of contents

- A. Projection
- B. Frame completion

## iv. References

* Direct construction using a Householder reflection.
-/

@[expose] public section

namespace GeneralRelativity.Bondi.Sky

open Leg

open scoped Matrix

/-!
## A. Projection
-/

/-- The Euclidean unit sphere in three Cartesian coordinates. -/
abbrev Direction := {n : Fin 3 → ℝ // ∑ i, n i ^ 2 = 1}

/-- Orthogonal frames, with either orientation allowed. -/
abbrev SkyFrame := {v : Entries // IsFrame v}

/-- Matrix with the direction in column zero. -/
private noncomputable def columns (v : Entries) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => if j = 0 then v (radial, i) else
    if j = 1 then v (first, i) else v (second, i)

private lemma rows (v : Entries) :
    IsFrame v ↔ columns v * (columns v)ᵀ = 1 := by
  have h (i j : Fin 3) :
      (columns v * (columns v)ᵀ) i j = MvPolynomial.eval v (gram i j) := by
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    norm_num [columns, gram, coord, east, north, MvPolynomial.mkDerivation_X]
  rw [← Matrix.ext_iff]
  simp only [h, Matrix.one_apply, IsFrame]

/-- The radial vector of each frame lies on the unit sphere. -/
lemma radial_unit (v : SkyFrame) : ∑ i : Fin 3, v.val (radial, i) ^ 2 = 1 := by
  have h : (columns v.val)ᵀ * columns v.val = 1 :=
    mul_eq_one_comm.mp ((rows v.val).mp v.property)
  have he := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) h
  simpa [Matrix.mul_apply, columns, pow_two] using he

/-- Forget the two tangent vectors. -/
def direction (v : SkyFrame) : Direction :=
  ⟨fun i => v.val (radial, i), radial_unit v⟩

/-!
## B. Frame completion
-/

/-- Symmetric rank-one correction of the identity. -/
private noncomputable def reflector (u : Fin 3 → ℝ) (c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - c * u i * u j

private lemma reflection_rows (u : Fin 3 → ℝ) (c : ℝ)
    (hc : c ^ 2 * (∑ i, u i ^ 2) = 2 * c) :
    reflector u c * (reflector u c)ᵀ = 1 := by
  ext i j
  have hp (k : Fin 3) :
      c * u i * u k * (c * u j * u k) = u i * u j * (c ^ 2 * u k ^ 2) := by ring
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [reflector, Matrix.of_apply, Matrix.transpose_apply, sub_mul, mul_sub, hp,
    Finset.sum_sub_distrib]
  simp only [ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero, ← Finset.mul_sum, hc]
  simp [eq_comm]
  ring

private lemma first_column (n : Direction) :
    ∃ M : Matrix (Fin 3) (Fin 3) ℝ, M * Mᵀ = 1 ∧ ∀ i, M i 0 = n.val i := by
  let u := fun i : Fin 3 => (if i = 0 then 1 else 0) - n.val i
  let c := (1 - n.val 0)⁻¹
  have hu : ∑ i, u i ^ 2 = 2 * (1 - n.val 0) := by
    have hn := n.property
    rw [Fin.sum_univ_three] at hn ⊢
    norm_num [u]
    linarith
  have hc : c ^ 2 * (∑ i, u i ^ 2) = 2 * c := by
    rw [hu]
    by_cases h : 1 - n.val 0 = 0
    · simp [c, h]
    · calc
        _ = 2 * c * (c * (1 - n.val 0)) := by ring
        _ = _ := by rw [show c * (1 - n.val 0) = 1 from inv_mul_cancel₀ h, mul_one]
  refine ⟨reflector u c, reflection_rows u c hc, fun i => ?_⟩
  change (if i = 0 then 1 else 0) - c * u i * u 0 = n.val i
  have hz : u 0 = 1 - n.val 0 := by simp [u]
  by_cases h : 1 - n.val 0 = 0
  · have hs : ∑ j, u j ^ 2 = 0 := by rw [hu, h, mul_zero]
    have hi := Finset.single_le_sum (f := fun j => u j ^ 2)
      (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)
    have he : u i = 0 := by nlinarith
    rw [he, mul_zero, zero_mul, sub_zero]
    exact sub_eq_zero.mp he
  · rw [hz, mul_right_comm, show c * (1 - n.val 0) = 1 from inv_mul_cancel₀ h, one_mul]
    unfold u
    ring

/-- Every direction is the radial vector of some orthonormal frame. -/
lemma direction_surjective : Function.Surjective direction := by
  intro n
  obtain ⟨M, hM, hn⟩ := first_column n
  let v : Entries := fun (a, i) => match a with
    | radial => M i 0
    | first => M i 1
    | second => M i 2
  have hv : columns v = M := by
    ext i j
    fin_cases j <;> norm_num [columns, v]
  have hf : IsFrame v := (rows v).mpr (by rw [hv]; exact hM)
  exact ⟨⟨v, hf⟩, Subtype.ext (funext hn)⟩

end GeneralRelativity.Bondi.Sky
