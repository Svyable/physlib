/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Linearized.TidalSensing
public import PhyslibAlpha.Relativity.General.Metrics.Linearized.VacuumRealization

/-!
# Minimum linear measurements of vacuum curvature

Ten scalar outputs suffice. Any fixed linear instrument with fewer than ten outputs
misses a nonzero vacuum curvature at every point.

## i. Overview

Each component of the decoder is zero or a signed entry of one of the decoded blocks.
This gives a linear decoder with an entrywise error bound. It has a left inverse,
and every decoded array is realized by a quadratic vacuum metric perturbation.
Thus a blind direction in the ten-dimensional reading space gives an actual field.

## ii. Key results

- `vacuumDecode_error` controls all components simultaneously.
- `vacuumRead_decode` recovers the ten prescribed readings.
- `exists_invisible_vacuum_curvature` proves the lower bound for linear instruments.

## iii. Table of contents

- A. Signed component selection
- B. Linear measurements and sharpness

## iv. References

* Direct consequences of the reconstruction and realization formulas.
-/

@[expose] public section

namespace GeneralRelativity.Metrics.Linearized

local notation "τ" => (Sum.inl 0 : FrameIndex)
local notation "sp" => (Sum.inr : Fin 3 → FrameIndex)

/-!
## A. Signed component selection
-/

private lemma pair_rule (p : (VacuumReadings → ℝ) → Prop) (hz : p (fun _ => 0))
    (hn : ∀ f, p f → p (fun y => -f y))
    (u v : VacuumReadings → Fin 3 → ℝ)
    (hu : ∀ i, p (fun y => u y i)) (hv : ∀ i, p (fun y => v y i)) (a b : FrameIndex) :
    p (fun y => pairFill (u y) (v y) a b) := by
  rcases a with _ | i <;> rcases b with _ | j
  · exact hz
  · exact hu j
  · exact hn _ (hu i)
  · fin_cases i <;> fin_cases j <;>
      first | exact hz | exact hv 0 | exact hv 1 | exact hv 2 |
        exact hn _ (hv 0) | exact hn _ (hv 1) | exact hn _ (hv 2)

private lemma component_rule (p : (VacuumReadings → ℝ) → Prop) (hz : p (fun _ => 0))
    (hn : ∀ f, p f → p (fun y => -f y))
    (he : ∀ i j, p (fun y => tidalDecode y.1 i j))
    (hb : ∀ i j, p (fun y => tidalDecode y.2 i j)) (a b c e : FrameIndex) :
    p (fun y => vacuumDecode y a b c e) := by
  refine pair_rule p hz hn
    (fun y i => pairFill (fun j => -tidalDecode y.1 i j) (tidalDecode y.2 i) c e)
    (fun y i => pairFill (fun j => tidalDecode y.2 j i) (tidalDecode y.1 i) c e) ?_ ?_ a b
  · intro i
    exact pair_rule p hz hn (fun y j => -tidalDecode y.1 i j) (fun y => tidalDecode y.2 i)
      (fun j => hn _ (he i j)) (hb i) c e
  · intro i
    exact pair_rule p hz hn (fun y j => tidalDecode y.2 j i) (fun y => tidalDecode y.1 i)
      (fun j => hb j i) (he i) c e

/-- Componentwise noise of size at most ε on each channel changes every decoded component
by at most ε. -/
lemma vacuumDecode_error {y z : VacuumReadings} {ε : ℝ}
    (he : ∀ i, |y.1 i - z.1 i| ≤ ε) (hb : ∀ i, |y.2 i - z.2 i| ≤ ε)
    (a b c e : FrameIndex) : |vacuumDecode y a b c e - vacuumDecode z a b c e| ≤ ε := by
  refine component_rule (fun f => |f y - f z| ≤ ε) ?_ ?_ (tidalDecode_error he)
    (tidalDecode_error hb) a b c e
  · simpa using (abs_nonneg _).trans (he 0)
  · intro f hf
    rw [neg_sub_neg, abs_sub_comm]
    exact hf

/-!
## B. Linear measurements and sharpness
-/

/-- The ten-channel instrument on covariant curvature arrays. -/
noncomputable def vacuumInstrument : CurvatureArray →ₗ[ℝ] VacuumReadings where
  toFun := vacuumRead
  map_add' R S := by
    apply Prod.ext
    · change tidalChannels (fun i j => -(R τ (sp i) τ (sp j) + S τ (sp i) τ (sp j))) = _
      simp only [neg_add]
      exact tidalInstrument.map_add (fun i j => -R τ (sp i) τ (sp j))
        (fun i j => -S τ (sp i) τ (sp j))
    · exact tidalInstrument.map_add (magneticBlock R) (magneticBlock S)
  map_smul' r R := by
    apply Prod.ext
    · change tidalChannels (fun i j => -(r * R τ (sp i) τ (sp j))) = _
      simp only [← mul_neg]
      exact tidalInstrument.map_smul r (fun i j => -R τ (sp i) τ (sp j))
    · exact tidalInstrument.map_smul r (magneticBlock R)

/-- Reading the decoded array returns the original records without constraints. -/
lemma vacuumRead_decode (y : VacuumReadings) : vacuumRead (vacuumDecode y) = y := by
  have he : (fun i j => -vacuumDecode y τ (sp i) τ (sp j)) = tidalDecode y.1 := by
    funext i j
    exact neg_neg _
  have hb : magneticBlock (vacuumDecode y) = tidalDecode y.2 := by
    funext i j
    fin_cases j <;> rfl
  unfold vacuumRead
  rw [he, hb, tidalChannels_decode, tidalChannels_decode]

private noncomputable def decodeLinear : VacuumReadings →ₗ[ℝ] CurvatureArray where
  toFun := vacuumDecode
  map_add' y z := by
    funext a b c e
    refine component_rule (fun f => f (y + z) = f y + f z) ?_ ?_ ?_ ?_ a b c e
    · simp
    · intro f hf
      change -f (y + z) = -f y + -f z
      rw [hf, neg_add]
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [tidalDecode] <;> ring
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [tidalDecode] <;> ring
  map_smul' r y := by
    funext a b c e
    refine component_rule (fun f => f (r • y) = r * f y) ?_ ?_ ?_ ?_ a b c e
    · simp
    · intro f hf
      change -f (r • y) = r * -f y
      rw [hf, mul_neg]
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [tidalDecode] <;> ring
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [tidalDecode] <;> ring

private lemma blind_reading {n : ℕ} (hn : n < 10) (L : VacuumReadings →ₗ[ℝ] (Fin n → ℝ)) :
    ∃ y, y ≠ 0 ∧ L y = 0 := by
  by_contra h
  have hi : Function.Injective L := by
    intro u v he
    by_contra hne
    exact h ⟨u - v, sub_ne_zero.mpr hne, by rw [map_sub, he, sub_self]⟩
  have hd := LinearMap.finrank_le_finrank_of_injective hi
  simp only [VacuumReadings, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin] at hd
  exact (Nat.not_le.mpr hn) hd

/-- Fewer than ten fixed scalar linear outputs cannot distinguish all vacuum curvature
arrays from zero, even with samples at every point. -/
lemma exists_invisible_vacuum_curvature {n : ℕ} (hn : n < 10)
    (L : CurvatureArray →ₗ[ℝ] (Fin n → ℝ)) :
    ∃ P : MetricPerturbation 3, (∀ x, P.IsC2At x) ∧ linearizedEinsteinVacuum P ∧
      ∃ R : CurvatureArray, R ≠ 0 ∧ L R = 0 ∧ ∀ x, loweredCurvature P x = R := by
  obtain ⟨y, hy, hL⟩ := blind_reading hn (L.comp decodeLinear)
  obtain ⟨P, hP, hv, hr⟩ := exists_constant_vacuum_curvature
    (tidalDecode_symm y.1) (tidalDecode_trace y.1) (tidalDecode_symm y.2) (tidalDecode_trace y.2)
  refine ⟨P, hP, hv, vacuumDecode y, ?_, hL, hr⟩
  intro hz
  apply hy
  calc
    y = vacuumInstrument (vacuumDecode y) := (vacuumRead_decode y).symm
    _ = 0 := by rw [hz, map_zero]

end GeneralRelativity.Metrics.Linearized
