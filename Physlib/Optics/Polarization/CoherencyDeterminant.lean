/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.Optics.Polarization.CoherencyMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Real.Sqrt

/-!

# Pure-field realization of polarization coherency matrices

## i. Overview

A singular positive-semidefinite two-dimensional coherency matrix is the outer product of
a Jones field, including the zero field. An arbitrary coherency matrix is the incoherent sum
of at most two such fields, by an explicit positive-pivot factorization.

The determinant also measures the Stokes cone defect, without introducing a second Stokes
representation. We use the circular-coordinate convention `S₃ = -2 Im C₀₁`.

## ii. Key results

- `Optics.CoherencyMatrix.exists_jones_iff_det_zero`: pure-field realization.
- `Optics.CoherencyMatrix.exists_sum_jones`: two-field incoherent decomposition.
- `Optics.CoherencyMatrix.stokes_defect_eq_four_det_re`: determinant and cone defect.
- `Optics.CoherencyMatrix.rank_eq_one_iff`: rank one excludes the dark state.
- `Optics.JonesMatrix.exists_jones_actCoherencyMatrix_of_det_zero`: singular optical action.

## iii. Table of contents

- A. Coherency determinants and the Stokes cone
- B. Jones realization and congruence

## iv. References

- M. Born and E. Wolf, *Principles of Optics*, 7th expanded ed., §10.9. [ref: born_wolf_optics]
- D. H. Goldstein, *Polarized Light*, 3rd ed., Chapter 10. [ref: goldstein_polarized_light]

-/

@[expose] public section

open Matrix
open scoped ComplexOrder Matrix

namespace Optics

/-!

## A. Coherency determinants and the Stokes cone

-/

namespace CoherencyMatrix

private lemma diag_re_nonneg (C : CoherencyMatrix) (i : Fin 2) :
    0 ≤ (C.mat i i).re :=
  (RCLike.nonneg_iff.mp (C.posSemidef.diag_nonneg (i := i))).1

private lemma diag_real (C : CoherencyMatrix) (i : Fin 2) :
    ((C.mat i i).re : ℂ) = C.mat i i := by
  apply Complex.ext
  · rfl
  · exact (RCLike.nonneg_iff.mp (C.posSemidef.diag_nonneg (i := i))).2.symm

private lemma lower_entry (C : CoherencyMatrix) : C.mat 1 0 = star (C.mat 0 1) :=
  (C.posSemidef.isHermitian.apply 1 0).symm

private lemma mat_form (C : CoherencyMatrix) :
    C.mat = !![((C.mat 0 0).re : ℂ), C.mat 0 1;
      star (C.mat 0 1), ((C.mat 1 1).re : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact (diag_real C 0).symm
  · rfl
  · exact lower_entry C
  · exact (diag_real C 1).symm

/-- Determinant in real diagonal and complex off-diagonal coordinates. -/
lemma det_eq_ofReal (C : CoherencyMatrix) :
    C.mat.det = (((C.mat 0 0).re * (C.mat 1 1).re -
      Complex.normSq (C.mat 0 1) : ℝ) : ℂ) := by
  calc
    C.mat.det = C.mat 0 0 * C.mat 1 1 - C.mat 0 1 * C.mat 1 0 := Matrix.det_fin_two _
    _ = _ := by
      rw [← diag_real C 0, ← diag_real C 1, lower_entry C, Complex.star_def,
        Complex.mul_conj]
      simp [Complex.ofReal_sub, Complex.ofReal_mul]

private lemma offdiag_bound (C : CoherencyMatrix) :
    Complex.normSq (C.mat 0 1) ≤ (C.mat 0 0).re * (C.mat 1 1).re := by
  have h := C.posSemidef.det_nonneg
  rw [det_eq_ofReal] at h
  have hr := (RCLike.nonneg_iff.mp h).1
  simpa [sub_nonneg] using hr

/-- The Stokes coordinate defect is four times the real determinant. -/
lemma stokes_defect_eq_four_det_re (C : CoherencyMatrix) :
    ((C.mat 0 0).re + (C.mat 1 1).re) ^ 2 -
      ((C.mat 0 0).re - (C.mat 1 1).re) ^ 2 -
      (2 * (C.mat 0 1).re) ^ 2 - (-2 * (C.mat 0 1).im) ^ 2 =
      4 * C.mat.det.re := by
  rw [det_eq_ofReal, Complex.ofReal_re, Complex.normSq_apply]
  ring

/-- The spatial Stokes coordinate norm is bounded by the intensity. -/
lemma stokes_spatial_sq_le_intensity_sq (C : CoherencyMatrix) :
    ((C.mat 0 0).re - (C.mat 1 1).re) ^ 2 +
      (2 * (C.mat 0 1).re) ^ 2 + (-2 * (C.mat 0 1).im) ^ 2 ≤
      ((C.mat 0 0).re + (C.mat 1 1).re) ^ 2 := by
  have h := (RCLike.nonneg_iff.mp C.posSemidef.det_nonneg).1
  change 0 ≤ C.mat.det.re at h
  linarith only [h, C.stokes_defect_eq_four_det_re]

/-- Zero intensity is precisely the dark coherency state. -/
lemma trace_re_eq_zero_iff (C : CoherencyMatrix) : C.mat.trace.re = 0 ↔ C = 0 := by
  constructor
  · intro h
    have htrace : (C.mat 0 0).re + (C.mat 1 1).re = 0 := by
      simpa [Matrix.trace, Fin.sum_univ_two] using h
    have ha := diag_re_nonneg C 0
    have hd := diag_re_nonneg C 1
    have ha0 : (C.mat 0 0).re = 0 := by linarith only [htrace, ha, hd]
    have hd0 : (C.mat 1 1).re = 0 := by linarith only [htrace, ha, hd]
    have hz0 : C.mat 0 1 = 0 := Complex.normSq_eq_zero.mp
      (le_antisymm (by simpa [ha0, hd0] using offdiag_bound C) (Complex.normSq_nonneg _))
    apply CoherencyMatrix.ext
    rw [mat_form C, ha0, hd0, hz0, mat_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rintro rfl
    simp

end CoherencyMatrix

/-!

## B. Jones realization and congruence

-/

/-- A Jones outer product always has zero determinant. -/
lemma JonesVector.det_toCoherencyMatrix (v : JonesVector) :
    v.toCoherencyMatrix.mat.det = 0 := by
  simp only [mat_toCoherencyMatrix, Matrix.det_fin_two, Matrix.vecMulVec_apply, Pi.star_apply]
  ring

@[simp]
lemma JonesVector.toCoherencyMatrix_zero : (0 : JonesVector).toCoherencyMatrix = 0 := by
  ext : 1
  simp

private def jonesPair (x y : ℂ) : JonesVector :=
  ⟨WithLp.toLp 2 ![x, y]⟩

private lemma mat_jonesPair (x y : ℂ) :
    (jonesPair x y).toCoherencyMatrix.mat = !![x * star x, x * star y;
      y * star x, y * star y] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma rightJones_mat (d : ℝ) (hd : 0 ≤ d) :
    (jonesPair 0 (Real.sqrt d : ℂ)).toCoherencyMatrix.mat = !![0, 0; 0, (d : ℂ)] := by
  rw [mat_jonesPair]
  ext i j
  fin_cases i <;> fin_cases j
  · simp
  · simp
  · simp
  · change (Real.sqrt d : ℂ) * star (Real.sqrt d : ℂ) = d
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt hd]

private lemma pivotJones_mat (a : ℝ) (z : ℂ) (ha : 0 < a) :
    (jonesPair (Real.sqrt a : ℂ) (star z / (Real.sqrt a : ℂ))).toCoherencyMatrix.mat =
      !![(a : ℂ), z; star z, ((Complex.normSq z / a : ℝ) : ℂ)] := by
  have hspos := Real.sqrt_pos.mpr ha
  have hs : (Real.sqrt a : ℂ) ≠ 0 := by exact_mod_cast hspos.ne'
  have hnorm : Complex.normSq (Real.sqrt a : ℂ) = a := by
    rw [Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt ha.le]
  rw [mat_jonesPair]
  ext i j
  fin_cases i <;> fin_cases j
  · change (Real.sqrt a : ℂ) * star (Real.sqrt a : ℂ) = a
    rw [Complex.star_def, Complex.mul_conj, hnorm]
  · change (Real.sqrt a : ℂ) * star (star z / (Real.sqrt a : ℂ)) = z
    have hconj : star (star z / (Real.sqrt a : ℂ)) = z / (Real.sqrt a : ℂ) := by
      simp
    rw [hconj]
    field_simp [hs]
  · change star z / (Real.sqrt a : ℂ) * star (Real.sqrt a : ℂ) = star z
    simp only [Complex.star_def, Complex.conj_ofReal]
    field_simp [hs]
  · change star z / (Real.sqrt a : ℂ) * star (star z / (Real.sqrt a : ℂ)) =
      ((Complex.normSq z / a : ℝ) : ℂ)
    simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_div, Complex.normSq_conj,
      hnorm]

/-- A coherency matrix is singular exactly when it is the outer product of one
Jones field, allowing the zero field. -/
lemma CoherencyMatrix.exists_jones_iff_det_zero (C : CoherencyMatrix) :
    (∃ v : JonesVector, v.toCoherencyMatrix = C) ↔ C.mat.det = 0 := by
  constructor
  · rintro ⟨v, rfl⟩
    exact v.det_toCoherencyMatrix
  · intro hdet
    let a := (C.mat 0 0).re
    let d := (C.mat 1 1).re
    let z := C.mat 0 1
    have ha : 0 ≤ a := C.diag_re_nonneg 0
    have hd : 0 ≤ d := C.diag_re_nonneg 1
    have hnorm : Complex.normSq z = a * d := by
      have hr : C.mat.det.re = 0 := by simp [hdet]
      rw [C.det_eq_ofReal, Complex.ofReal_re] at hr
      exact (sub_eq_zero.mp hr).symm
    by_cases ha0 : a = 0
    · have hz0 : z = 0 := Complex.normSq_eq_zero.mp (by simpa [ha0] using hnorm)
      refine ⟨jonesPair 0 (Real.sqrt d : ℂ), CoherencyMatrix.ext ?_⟩
      rw [rightJones_mat d hd, C.mat_form]
      change !![0, 0; 0, (d : ℂ)] = !![(a : ℂ), z; star z, (d : ℂ)]
      simp [ha0, hz0]
    · have haPos := lt_of_le_of_ne ha (Ne.symm ha0)
      have hdiv : Complex.normSq z / a = d := (div_eq_iff ha0).2 (by simpa [mul_comm] using hnorm)
      refine ⟨jonesPair (Real.sqrt a : ℂ) (star z / (Real.sqrt a : ℂ)), CoherencyMatrix.ext ?_⟩
      rw [pivotJones_mat a z haPos, hdiv, C.mat_form]

/-- Every physical coherency matrix is the incoherent sum of at most two Jones fields. -/
lemma CoherencyMatrix.exists_sum_jones (C : CoherencyMatrix) :
    ∃ u v : JonesVector, u.toCoherencyMatrix + v.toCoherencyMatrix = C := by
  let a := (C.mat 0 0).re
  let d := (C.mat 1 1).re
  let z := C.mat 0 1
  have ha : 0 ≤ a := C.diag_re_nonneg 0
  have hd : 0 ≤ d := C.diag_re_nonneg 1
  have hz : Complex.normSq z ≤ a * d := C.offdiag_bound
  by_cases ha0 : a = 0
  · have hz0 : z = 0 := Complex.normSq_eq_zero.mp
        (le_antisymm (by simpa [ha0] using hz) (Complex.normSq_nonneg _))
    refine ⟨jonesPair 0 (Real.sqrt d : ℂ), 0, CoherencyMatrix.ext ?_⟩
    rw [JonesVector.toCoherencyMatrix_zero, add_zero, rightJones_mat d hd, C.mat_form]
    change !![0, 0; 0, (d : ℂ)] = !![(a : ℂ), z; star z, (d : ℂ)]
    simp [ha0, hz0]
  · have haPos := lt_of_le_of_ne ha (Ne.symm ha0)
    let r := d - Complex.normSq z / a
    have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_iff₀ haPos).2 (by simpa [mul_comm] using hz))
    refine ⟨jonesPair (Real.sqrt a : ℂ) (star z / (Real.sqrt a : ℂ)),
      jonesPair 0 (Real.sqrt r : ℂ), CoherencyMatrix.ext ?_⟩
    rw [CoherencyMatrix.mat_add, pivotJones_mat a z haPos, rightJones_mat r hr, C.mat_form]
    ext i j
    fin_cases i <;> fin_cases j
    · simp [a]
    · simp [z]
    · simp [z]
    · change ((Complex.normSq z / a : ℝ) : ℂ) + (r : ℂ) = (d : ℂ)
      simp [r, Complex.ofReal_sub]

/-- A non-dark coherency state is rank one precisely when it is singular. -/
lemma CoherencyMatrix.rank_eq_one_iff (C : CoherencyMatrix) :
    C.mat.rank = 1 ↔ C ≠ 0 ∧ C.mat.det = 0 := by
  constructor
  · intro hr
    refine ⟨?_, ?_⟩
    · rintro rfl
      simp at hr
    · by_contra hdet
      have h := Matrix.rank_of_det_ne_zero hdet
      simp [hr] at h
  · rintro ⟨hn, hdet⟩
    obtain ⟨v, hv⟩ := C.exists_jones_iff_det_zero.mpr hdet
    have hle : C.mat.rank ≤ 1 := by
      rw [← hv, JonesVector.mat_toCoherencyMatrix]
      exact Matrix.rank_vecMulVec_le _ _
    have hne : C.mat.rank ≠ 0 := by
      intro h0
      have hr : Module.finrank ℂ C.mat.mulVecLin.range = 0 := by
        rw [Matrix.finrank_range_mulVecLin, h0]
      have hlin := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hr)
      apply hn
      apply CoherencyMatrix.ext
      apply Matrix.mulVecLin_injective
      simpa using hlin
    omega

/-- Congruence by a Jones matrix multiplies the determinant by its squared determinant norm. -/
lemma JonesMatrix.det_actCoherencyMatrix (J : JonesMatrix) (C : CoherencyMatrix) :
    (J.actCoherencyMatrix C).mat.det = (Complex.normSq J.mat.det : ℂ) * C.mat.det := by
  rw [mat_actCoherencyMatrix, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
  calc
    J.mat.det * C.mat.det * star J.mat.det =
      (J.mat.det * star J.mat.det) * C.mat.det := by ring
    _ = _ := by rw [Complex.star_def, Complex.mul_conj]

/-- Every input to a singular Jones element has a pure-field realization on output
(the output could be dark). -/
lemma JonesMatrix.exists_jones_actCoherencyMatrix_of_det_zero
    (J : JonesMatrix) (C : CoherencyMatrix) (hJ : J.mat.det = 0) :
    ∃ v : JonesVector, v.toCoherencyMatrix = J.actCoherencyMatrix C := by
  apply (CoherencyMatrix.exists_jones_iff_det_zero _).mpr
  rw [J.det_actCoherencyMatrix, hJ]
  simp

/-- The identity coherency matrix, an equally weighted diagonal mixture, is not
the outer product of one Jones field. -/
lemma CoherencyMatrix.not_exists_jones_of_mat_one (C : CoherencyMatrix) (h : C.mat = 1) :
    ¬ ∃ v : JonesVector, v.toCoherencyMatrix = C := by
  rw [C.exists_jones_iff_det_zero, h, Matrix.det_one]
  exact one_ne_zero

end Optics
