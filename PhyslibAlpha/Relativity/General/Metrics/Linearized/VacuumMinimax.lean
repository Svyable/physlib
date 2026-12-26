/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Linearized.VacuumSensing

/-!
# Sharp uncertainty radius of vacuum curvature

Fix any observed record and allow separate absolute errors in the electric and magnetic
channels. The smallest guaranteed maximum error over all covariant components is the
larger of those two tolerances.

## i. Overview

Decoding the observed record attains the bound. For the converse, translate all readings
to the two opposite corners of the error box. Both records arise from smooth vacuum
fields. One electric shear and one magnetic shear then force the two lower bounds for
any proposed array, including one chosen by a nonlinear estimator.

## ii. Key results

- `vacuumDecode_covers` is the uniform guarantee for the explicit decoder.
- `vacuumRadius_iff` characterizes achievable radii at each observed record.

## iii. Table of contents

- A. Uniform guarantee
- B. Sharpness

## iv. References

* Direct application of the constant vacuum realizations and reconstruction formulas.
-/

@[expose] public section

namespace GeneralRelativity.Metrics.Linearized

open scoped SpaceTime

local notation "τ" => (Sum.inl 0 : FrameIndex)
local notation "sp" => (Sum.inr : Fin 3 → FrameIndex)

variable {y : VacuumReadings} {δE δB r : ℝ}

/-!
## A. Uniform guarantee
-/

/-- Componentwise coverage of every linearized vacuum field compatible with the data. -/
def VacuumCovers (y : VacuumReadings) (δE δB r : ℝ) (R : CurvatureArray) : Prop :=
  ∀ (P : MetricPerturbation 3) (x : SpaceTime 3), P.IsC2At x → linearizedEinsteinVacuum P →
    (∀ i, |(vacuumRead (loweredCurvature P x)).1 i - y.1 i| ≤ δE) →
    (∀ i, |(vacuumRead (loweredCurvature P x)).2 i - y.2 i| ≤ δB) →
    ∀ a b c e, |loweredCurvature P x a b c e - R a b c e| ≤ r

/-- The exact decoder achieves the larger of the two channel tolerances. -/
lemma vacuumDecode_covers (hr : max δE δB ≤ r) : VacuumCovers y δE δB r (vacuumDecode y) := by
  intro P x hP hv he hb a b c e
  have h := vacuumDecode_error (y := vacuumRead (loweredCurvature P x)) (z := y) (ε := r)
    (fun i => (he i).trans (max_le_iff.mp hr).1)
    (fun i => (hb i).trans (max_le_iff.mp hr).2) a b c e
  rw [vacuumDecode_exact hP hv] at h
  exact h

/-!
## B. Sharpness
-/

private lemma corner {R : CurvatureArray} (h : VacuumCovers y δE δB r R)
    (u v : ℝ) (hu : |u| ≤ δE) (hv : |v| ≤ δB) :
    |-(y.1 2 + u) - R τ (sp 0) τ (sp 1)| ≤ r ∧
    |y.2 2 + v - R τ (sp 0) (sp 2) (sp 0)| ≤ r := by
  let z : VacuumReadings := (fun i => y.1 i + u, fun i => y.2 i + v)
  obtain ⟨P, hP, hw, he⟩ := exists_constant_vacuum_curvature
    (tidalDecode_symm z.1) (tidalDecode_trace z.1) (tidalDecode_symm z.2) (tidalDecode_trace z.2)
  have hz : loweredCurvature P 0 = vacuumDecode z := he 0
  have hc := h P 0 (hP 0) hw
  rw [hz, vacuumRead_decode] at hc
  have ha : ∀ i, |z.1 i - y.1 i| ≤ δE := by
    intro i
    change |y.1 i + u - y.1 i| ≤ δE
    rw [add_sub_cancel_left]
    exact hu
  have hb : ∀ i, |z.2 i - y.2 i| ≤ δB := by
    intro i
    change |y.2 i + v - y.2 i| ≤ δB
    rw [add_sub_cancel_left]
    exact hv
  exact ⟨hc ha hb τ (sp 0) τ (sp 1), hc ha hb τ (sp 0) (sp 2) (sp 0)⟩

/-- At every observed record the minimax radius is exactly the larger tolerance. -/
lemma vacuumRadius_iff (hE : 0 ≤ δE) (hB : 0 ≤ δB) :
    (∃ R, VacuumCovers y δE δB r R) ↔ max δE δB ≤ r := by
  constructor
  · rintro ⟨R, h⟩
    obtain ⟨ep, bp⟩ := corner h δE δB (abs_of_nonneg hE).le (abs_of_nonneg hB).le
    obtain ⟨em, bm⟩ := corner h (-δE) (-δB) (by rw [abs_neg, abs_of_nonneg hE])
      (by rw [abs_neg, abs_of_nonneg hB])
    apply max_le
    · linarith only [(abs_le.mp ep).1, (abs_le.mp em).2]
    · linarith only [(abs_le.mp bp).2, (abs_le.mp bm).1]
  · exact fun hr => ⟨vacuumDecode y, vacuumDecode_covers hr⟩

end GeneralRelativity.Metrics.Linearized
