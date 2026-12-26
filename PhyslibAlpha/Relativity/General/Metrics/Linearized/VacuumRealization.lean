/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Linearized.TidalRealization
public import PhyslibAlpha.Relativity.General.Metrics.Linearized.VacuumRecovery

/-!
# Simultaneous electric and magnetic vacuum realization

Two arbitrary symmetric trace-free spatial blocks arise from one quadratic perturbation.

## i. Overview

Use the electric quadratic form on the diagonal. For a magnetic block B, let A be
its rows expanded into alternating spatial pairs. The time-space coefficient in
direction k has symmetric quadratic matrix (Aᵢⱼₖ + Aⱼᵢₖ)/3. The magnetic trace
condition ensures that antisymmetrizing its derivatives returns exactly B.
The resulting fields solve the linearized equations without decay conditions at infinity.

## ii. Key results

- `exists_constant_vacuum_curvature` realizes both blocks at every point.

## iii. Table of contents

- A. Quadratic metric coefficients
- B. Electric, magnetic and spatial components
- C. Joint realization

## iv. References

* Calculation using `tidalQuadratic_second` and the oriented pairs in `VacuumPairs`.
-/

@[expose] public section

namespace GeneralRelativity.Metrics.Linearized

local notation "τ" => (Sum.inl 0 : FrameIndex)
local notation "sp" => (Sum.inr : Fin 3 → FrameIndex)

variable {E B : SpatialBlock}

/-!
## A. Quadratic metric coefficients
-/

private noncomputable def mix (B : SpatialBlock) (k i j : Fin 3) : ℝ :=
  (pairFill 0 (B i) (sp j) (sp k) + pairFill 0 (B j) (sp i) (sp k)) / 3

private noncomputable def coeff (E B : SpatialBlock) (i j : Fin 3) :
    FrameIndex → FrameIndex → ℝ
  | .inl _, .inl _ => E i j
  | .inl _, .inr k => mix B k i j
  | .inr k, .inl _ => mix B k i j
  | .inr k, .inr l => if k = l then E i j else 0

private noncomputable def table (E B : SpatialBlock) (a b : FrameIndex) :
    FrameIndex → FrameIndex → ℝ
  | .inr i, .inr j => coeff E B i j a b
  | _, _ => 0

private lemma table_swap (E B : SpatialBlock) (a b : FrameIndex) :
    table E B a b = table E B b a := by
  funext m n
  rcases m with _ | i <;> rcases n with _ | j
  · rfl
  · rfl
  · rfl
  · cases a <;> cases b <;> simp [table, coeff, eq_comm]

private lemma table_symm (hs : ∀ i j, E i j = E j i) (B : SpatialBlock) (a b m n : FrameIndex) :
    table E B a b m n = table E B a b n m := by
  rcases m with _ | i <;> rcases n with _ | j
  · rfl
  · rfl
  · rfl
  · cases a <;> cases b <;> simp [table, coeff, hs i j, mix, add_comm]

private noncomputable def model (E B : SpatialBlock) : MetricPerturbation 3 where
  h x := CoordinateMetric.covTensorOfComp fun a b => tidalQuadratic (table E B a b) x
  symm x := CoordinateMetric.covTensorOfComp_symm _ (by
    intro a b
    rw [table_swap E B a b])

private lemma model_comp (E B : SpatialBlock) (x : SpaceTime 3) (a b : FrameIndex) :
    (model E B).hComp x a b = tidalQuadratic (table E B a b) x := by
  simp [model, MetricPerturbation.hComp, CoordinateMetric.covTensorOfComp_basis_repr]

private lemma model_smooth (E B : SpatialBlock) (x : SpaceTime 3) : (model E B).IsC2At x := by
  intro a b
  simp only [model_comp]
  exact tidalQuadratic_smooth _ _

private lemma model_second (hs : ∀ i j, E i j = E j i) (B : SpatialBlock)
    (x : SpaceTime 3) (m n a b : FrameIndex) :
    metricSecond (model E B) x m n a b = 2 * table E B a b n m := by
  simp only [metricSecond, model_comp]
  exact tidalQuadratic_second (table_symm hs B a b) x m n

/-!
## B. Electric, magnetic and spatial components
-/

private lemma model_electric (hs : ∀ i j, E i j = E j i) (B : SpatialBlock)
    (x : SpaceTime 3) : tidalBlock (model E B) x = E := by
  funext i j
  have h := loweredCurvature_second (model_smooth E B x) τ (sp i) τ (sp j)
  rw [loweredCurvature_electric (model_smooth E B x)] at h
  simp [model_second hs, table, coeff] at h
  linarith only [h]

private lemma mix_diff (ht : ∑ i, B i i = 0) (i j : Fin 3) :
    mix B (j + 2) i (j + 1) - mix B (j + 1) i (j + 2) = B i j := by
  rw [Fin.sum_univ_three] at ht
  fin_cases i <;> fin_cases j <;> norm_num [mix, pairFill] <;> linarith only [ht]

private lemma model_magnetic (hs : ∀ i j, E i j = E j i) (ht : ∑ i, B i i = 0)
    (x : SpaceTime 3) : magneticBlock (loweredCurvature (model E B) x) = B := by
  funext i j
  have h := loweredCurvature_second (model_smooth E B x) τ (sp i) (sp (j + 1)) (sp (j + 2))
  simp [model_second hs, table, coeff] at h
  unfold magneticBlock
  linarith only [h, mix_diff ht i j]

private lemma model_spatial (hs : ∀ i j, E i j = E j i) (ht : ∑ i, E i i = 0)
    (B : SpatialBlock) (x : SpaceTime 3) :
    spatialCurvature (loweredCurvature (model E B) x) = E := by
  funext i j
  have h := loweredCurvature_second (model_smooth E B x)
    (sp (i + 1)) (sp (i + 2)) (sp (j + 1)) (sp (j + 2))
  simp only [model_second hs, table, coeff] at h
  rw [Fin.sum_univ_three] at ht
  unfold spatialCurvature
  fin_cases i <;> fin_cases j <;> norm_num at h ⊢ <;>
    linarith only [h, ht, hs 0 1, hs 0 2, hs 1 2]

/-!
## C. Joint realization
-/

/-- No further algebraic constraints link the two trace-free symmetric blocks.
A single smooth vacuum perturbation realizes the entire array everywhere. -/
lemma exists_constant_vacuum_curvature (hs : ∀ i j, E i j = E j i) (ht : ∑ i, E i i = 0)
    (hb : ∀ i j, B i j = B j i) (hu : ∑ i, B i i = 0) :
    ∃ P : MetricPerturbation 3, (∀ x, P.IsC2At x) ∧ linearizedEinsteinVacuum P ∧
      ∀ x, loweredCurvature P x = curvatureBlocks E B E := by
  have he (x : SpaceTime 3) : loweredCurvature (model E B) x = curvatureBlocks E B E := by
    rw [loweredCurvature_blocks (model_smooth E B x), model_electric hs, model_magnetic hs hu,
      model_spatial hs ht]
  refine ⟨model E B, model_smooth E B, ?_, he⟩
  intro x a b
  have hr (i j : FrameIndex) : linearizedRicci (model E B) x i j = 0 := by
    rw [← frameRicci_lowered, he, frameRicci_vacuum_blocks hs ht hb]
  simp [linearizedEinstein, linearizedRicciScalar, hr]

end GeneralRelativity.Metrics.Linearized
