/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Linearized.VacuumSensing

/-!
# Adaptive measurements of vacuum curvature

A deterministic instrument can use previous readings to choose both where to sample
and which scalar linear combination of curvature components to measure.

## i. Overview

Along the all-zero record the instrument chooses a fixed list of linear maps. A constant
vacuum field in their common kernel generates that very record. Rescaling the field
allows one curvature component to take any value while preserving every reading.
The class here imposes no global amplitude bound or asymptotic decay.

## ii. Key results

- `vacuumRecord_unique` gives uniqueness of the record for a fixed field.
- `vacuumRecord_blind_component` gives an undetermined component for every strategy
  using fewer than ten readings.
- `vacuumRecord_unbounded_error` rules out any finite uniform error bound.

## iii. Table of contents

- A. Adaptive records
- B. Indistinguishable vacuum fields

## iv. References

* Direct consequence of the constant-curvature realization and linear lower bound.
-/

@[expose] public section

namespace GeneralRelativity.Metrics.Linearized

open scoped SpaceTime

variable {n : ℕ}

/-!
## A. Adaptive records
-/

/-- Each query selects an event and a scalar linear functional using only earlier data. -/
abbrev VacuumStrategy (n : ℕ) :=
  (i : Fin n) → (Fin i.val → ℝ) → SpaceTime 3 × (CurvatureArray →ₗ[ℝ] ℝ)

/-- The first i observations, excluding the observation at i. -/
def vacuumHistory (y : Fin n → ℝ) (i : Fin n) : Fin i.val → ℝ :=
  fun j => y ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩

/-- Every reading comes from the query selected by the preceding readings. -/
def IsVacuumRecord (A : VacuumStrategy n) (P : MetricPerturbation 3) (y : Fin n → ℝ) : Prop :=
  ∀ i, y i = (A i (vacuumHistory y i)).2 (loweredCurvature P (A i (vacuumHistory y i)).1)

/-- A fixed field cannot give two different records under a deterministic strategy. -/
lemma vacuumRecord_unique {A : VacuumStrategy n} {P : MetricPerturbation 3}
    {y z : Fin n → ℝ} (hy : IsVacuumRecord A P y) (hz : IsVacuumRecord A P z) : y = z := by
  suffices ∀ m : ℕ, ∀ i : Fin n, i.val < m → y i = z i from funext fun i => this n i i.isLt
  intro m
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    intro i hi
    have he : vacuumHistory y i = vacuumHistory z i := by
      funext j
      exact ih ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩
        (Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ hi))
    rw [hy i, hz i, he]

/-!
## B. Indistinguishable vacuum fields
-/

/-- Below ten readings, a single component can take every real value on the zero record,
even when the instrument moves between observations. -/
lemma vacuumRecord_blind_component (hn : n < 10) (A : VacuumStrategy n) :
    ∃ a b c e : FrameIndex, ∀ v : ℝ, ∃ P : MetricPerturbation 3,
      (∀ x, P.IsC2At x) ∧ linearizedEinsteinVacuum P ∧
      (∀ x, loweredCurvature P x a b c e = v) ∧ (∀ y, IsVacuumRecord A P y ↔ y = 0) := by
  let L : CurvatureArray →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi fun i => (A i 0).2
  obtain ⟨P, hP, hv, R, hr, hL, he⟩ := exists_invisible_vacuum_curvature hn L
  obtain ⟨a, b, c, e, ha⟩ : ∃ a b c e, R a b c e ≠ 0 := by
    by_contra! h
    apply hr
    funext a b c e
    exact h a b c e
  refine ⟨a, b, c, e, ?_⟩
  intro v
  let r := v / R a b c e
  let Q := MetricPerturbation.scale r P
  have hQ (x : SpaceTime 3) : loweredCurvature Q x = r • R := by
    rw [← he x]
    funext i j k l
    change loweredCurvature (MetricPerturbation.scale r P) x i j k l =
      r * loweredCurvature P x i j k l
    unfold loweredCurvature
    rw [linearizedRiemann_scale r (hP x), mul_left_comm]
  have hz : IsVacuumRecord A Q 0 := by
    intro i
    have hi : (A i 0).2 R = 0 := congrFun hL i
    change 0 = (A i 0).2 (loweredCurvature Q (A i 0).1)
    rw [hQ, map_smul, hi, smul_zero]
  refine ⟨Q, ?_, linearizedEinsteinVacuum.scale r hP hv, ?_, ?_⟩
  · intro x i j
    unfold Q
    simp only [MetricPerturbation.hComp_scale]
    exact contDiffAt_const.mul (hP x i j)
  · intro x
    rw [hQ]
    exact div_mul_cancel₀ v ha
  · intro y
    exact ⟨fun hy => vacuumRecord_unique hy hz, fun h => h.symm ▸ hz⟩

/-- Every estimator from fewer than ten adaptive linear readings has unbounded worst-case
component error, already on smooth constant-curvature vacuum examples. -/
lemma vacuumRecord_unbounded_error (hn : n < 10) (A : VacuumStrategy n)
    (estimate : (Fin n → ℝ) → CurvatureArray) (M : ℝ) :
    ∃ P : MetricPerturbation 3, (∀ x, P.IsC2At x) ∧ linearizedEinsteinVacuum P ∧
      IsVacuumRecord A P 0 ∧ ∃ a b c e, ∀ x,
        M < |loweredCurvature P x a b c e - estimate 0 a b c e| := by
  obtain ⟨a, b, c, e, h⟩ := vacuumRecord_blind_component hn A
  obtain ⟨P, hP, hv, he, hz⟩ := h (estimate 0 a b c e + M + 1)
  refine ⟨P, hP, hv, (hz 0).2 rfl, a, b, c, e, ?_⟩
  intro x
  rw [he]
  apply lt_of_lt_of_le _ (le_abs_self _)
  linarith

end GeneralRelativity.Metrics.Linearized
