/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Linearized.NewtonianPerturbation
public import PhyslibAlpha.Relativity.General.Metrics.Linearized.TidalBlock

/-!
# Realizing constant vacuum tides

Every symmetric trace-free spatial matrix is the electric tidal block of a static
quadratic solution of the linearized vacuum Einstein equations.

## i. Overview

Extend the prescribed spatial matrix by a zero time row and column. Use its quadratic
form as the common diagonal metric perturbation. The time entries of the extended
matrix and the spatial trace vanish, so all Ricci components cancel. This polynomial
is a solution of the linearized equations with no claim of decay at infinity.

## ii. Key results

- `exists_constant_vacuum_tides` realizes the prescribed block everywhere.

## iii. Table of contents

- A. Quadratic perturbations
- B. Vacuum realization

## iv. References

* Direct substitution into the curvature and vacuum equations in `TidalBlock`.
-/

@[expose] public section

namespace GeneralRelativity.Metrics.Linearized

open scoped SpaceTime

/-!
## A. Quadratic perturbations
-/

private abbrev Ix := Fin 1 ⊕ Fin 3

private noncomputable def rowForm (H : Ix → Ix → ℝ) (i : Ix) (x : SpaceTime 3) : ℝ :=
  ∑ j, H i j * x j

private noncomputable def quad (H : Ix → Ix → ℝ) (x : SpaceTime 3) : ℝ :=
  ∑ i, x i * rowForm H i x

private lemma row_smooth (H : Ix → Ix → ℝ) (i : Ix) (x : SpaceTime 3) :
    ContDiffAt ℝ 2 (rowForm H i) x := by
  unfold rowForm
  refine ContDiffAt.sum (s := Finset.univ) (fun j _ => ?_)
  exact contDiffAt_const.mul (SpaceTime.contDiffAt_coord j 2 x)

private lemma row_deriv (H : Ix → Ix → ℝ) (i m : Ix) (x : SpaceTime 3) :
    ∂_ m (rowForm H i) x = H i m := by
  unfold rowForm
  rw [SpaceTime.deriv_sum_at m (fun j y => H i j * y j)
    (fun j => (SpaceTime.differentiableAt_coord j x).const_mul _)]
  simp [SpaceTime.deriv_const_mul_at _ _ (SpaceTime.differentiableAt_coord _ x),
    SpaceTime.deriv_apply_self, mul_ite]

private lemma quad_deriv {H : Ix → Ix → ℝ} (hs : ∀ i j, H i j = H j i) (m : Ix) :
    ∂_ m (quad H) = fun x => 2 * rowForm H m x := by
  funext x
  have hd (i : Ix) := (row_smooth H i x).differentiableAt (by norm_num)
  have term (i : Ix) : ∂_ m (fun y : SpaceTime 3 => y i * rowForm H i y) x =
      (if m = i then rowForm H i x else 0) + H m i * x i := by
    rw [SpaceTime.deriv_mul_at m (SpaceTime.differentiableAt_coord i x) (hd i),
      SpaceTime.deriv_apply_self, row_deriv, hs i m, mul_comm (x i)]
    simp [ite_mul]
  unfold quad
  rw [SpaceTime.deriv_sum_at m (fun i y => y i * rowForm H i y)
    (fun i => (SpaceTime.differentiableAt_coord i x).mul (hd i))]
  simp only [term, Finset.sum_add_distrib]
  simp [rowForm, two_mul]

/-- Quadratic metric coefficient on spacetime, also used for mixed time-space entries. -/
noncomputable def tidalQuadratic (H : (Fin 1 ⊕ Fin 3) → (Fin 1 ⊕ Fin 3) → ℝ)
    (x : SpaceTime 3) : ℝ :=
  ∑ i, x i * ∑ j, H i j * x j

lemma tidalQuadratic_smooth (H : (Fin 1 ⊕ Fin 3) → (Fin 1 ⊕ Fin 3) → ℝ) (x : SpaceTime 3) :
    ContDiffAt ℝ 2 (tidalQuadratic H) x := by
  change ContDiffAt ℝ 2 (quad H) x
  unfold quad
  refine ContDiffAt.sum (s := Finset.univ) (fun i _ => ?_)
  exact (SpaceTime.contDiffAt_coord i 2 x).mul (row_smooth H i x)

/-- A symmetric coefficient table is half the Hessian of its quadratic form. -/
lemma tidalQuadratic_second {H : (Fin 1 ⊕ Fin 3) → (Fin 1 ⊕ Fin 3) → ℝ}
    (hs : ∀ i j, H i j = H j i) (x : SpaceTime 3) (m n : Fin 1 ⊕ Fin 3) :
    ∂_ m (∂_ n (tidalQuadratic H)) x = 2 * H n m := by
  change ∂_ m (∂_ n (quad H)) x = _
  rw [quad_deriv hs, SpaceTime.deriv_const_mul_at _ _
    ((row_smooth H n x).differentiableAt (by norm_num)), row_deriv]

private noncomputable def field (H : Ix → Ix → ℝ) : MetricPerturbation 3 :=
  newtonianPerturbation (fun x => -(quad H x) / 2)

private lemma field_comp (H : Ix → Ix → ℝ) (x : SpaceTime 3) (a b : Ix) :
    (field H).hComp x a b = if a = b then quad H x else 0 := by
  unfold field
  by_cases he : a = b
  · subst b
    rw [newtonianPerturbation_hComp_self, ite_eq_left (rfl : a = a)]
    ring
  · rw [newtonianPerturbation_hComp_of_ne _ _ he, ite_eq_right he]

private lemma field_smooth (H : Ix → Ix → ℝ) (x : SpaceTime 3) : (field H).IsC2At x := by
  intro a b
  by_cases he : a = b
  · have e : (fun y => (field H).hComp y a b) = quad H :=
      funext fun y => (field_comp H y a b).trans (ite_eq_left he)
    rw [e]
    exact tidalQuadratic_smooth H x
  · simp only [field_comp, ite_eq_right he]
    exact contDiffAt_const

private lemma field_second {H : Ix → Ix → ℝ} (hs : ∀ i j, H i j = H j i)
    (x : SpaceTime 3) (m n a b : Ix) :
    ∂_ m (∂_ n (fun y => (field H).hComp y a b)) x = if a = b then 2 * H n m else 0 := by
  by_cases he : a = b
  · have e : (fun y => (field H).hComp y a b) = quad H :=
      funext fun y => (field_comp H y a b).trans (ite_eq_left he)
    rw [e, ite_eq_left he]
    exact tidalQuadratic_second hs x m n
  · have e : (fun y => (field H).hComp y a b) = fun _ => (0 : ℝ) :=
      funext fun y => (field_comp H y a b).trans (ite_eq_right he)
    have hz : ∂_ n (fun _ : SpaceTime 3 => (0 : ℝ)) = fun _ => (0 : ℝ) :=
      funext fun y => SpaceTime.deriv_const_at _ _ y
    rw [e, hz, SpaceTime.deriv_const_at, ite_eq_right he]

/-!
## B. Vacuum realization
-/

private lemma field_ricci {H : Ix → Ix → ℝ} (hs : ∀ i j, H i j = H j i)
    (x : SpaceTime 3) (i j : Ix) :
    linearizedRicci (field H) x i j =
      minkowskiMatrix j j * H i j - (∑ r : Ix, minkowskiMatrix r r) * H i j -
      (if j = i then ∑ r : Ix, minkowskiMatrix r r * H r r else 0) +
      minkowskiMatrix i i * H i j := by
  have term (r : Ix) : linearizedRiemann (field H) x r i r j =
      (if j = r then minkowskiMatrix r r * H i r else 0) - minkowskiMatrix r r * H i j -
      (if j = i then minkowskiMatrix r r * H r r else 0) +
      (if r = i then minkowskiMatrix r r * H r j else 0) := by
    have h := linearizedRiemann_second (field_smooth H x) r i r j
    simp only [field_second hs] at h
    split_ifs at h ⊢ <;> linarith only [h]
  simp only [linearizedRicci, term, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  by_cases he : j = i <;> simp [he, ← Finset.sum_mul]

private noncomputable def extend (T : Fin 3 → Fin 3 → ℝ) : Ix → Ix → ℝ
  | .inr i, .inr j => T i j
  | _, _ => 0

private lemma field_vacuum {T : Fin 3 → Fin 3 → ℝ}
    (hs : ∀ i j, extend T i j = extend T j i) (ht : ∑ i, T i i = 0) :
    linearizedEinsteinVacuum (field (extend T)) := by
  have hη : (∑ r : Ix, minkowskiMatrix r r) = -2 := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_one]
    norm_num [Fin.sum_univ_succ]
  have htr : (∑ r : Ix, minkowskiMatrix r r * extend T r r) = 0 := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_one]
    simp [extend, ht]
  intro x a b
  have hr (i j : Ix) : linearizedRicci (field (extend T)) x i j = 0 := by
    rw [field_ricci hs, hη, htr]
    cases i <;> cases j <;> simp [extend]
    ring
  simp [linearizedEinstein, linearizedRicciScalar, hr]

/-- Every symmetric trace-free block occurs at every point of a single smooth vacuum
solution. The construction is quadratic in the spatial coordinates. -/
lemma exists_constant_vacuum_tides (T : Fin 3 → Fin 3 → ℝ)
    (hs : ∀ i j, T i j = T j i) (ht : ∑ i, T i i = 0) :
    ∃ P : MetricPerturbation 3, (∀ x, P.IsC2At x) ∧ linearizedEinsteinVacuum P ∧
      ∀ x, tidalBlock P x = T := by
  have he : ∀ i j, extend T i j = extend T j i := by
    intro i j
    cases i <;> cases j
    · rfl
    · rfl
    · rfl
    · exact hs _ _
  refine ⟨field (extend T), field_smooth _, field_vacuum he ht, ?_⟩
  intro x
  funext i j
  have h := linearizedRiemann_second (field_smooth (extend T) x)
    (.inr i) (.inl 0) (.inr j) (.inl 0)
  simp only [field_second he, minkowskiMatrix.inr_i_inr_i] at h
  simp [extend] at h
  unfold tidalBlock
  linarith only [h]

end GeneralRelativity.Metrics.Linearized
