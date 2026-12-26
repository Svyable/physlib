/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.SecondAction
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Energetic particle loss cones

A moment error widens the possible loss cone by an explicit amount.

## i. Overview

Use positive gyrofrequency as the field strength in normalized units.
A particle of specific energy E leaves the midplane with pitch cosine q.
At a throat of strength H, reaching the throat requires enough energy for
the magnetic potential there. A separate scalar test also allows a fixed
potential cost U. The full Lorentz application uses U equal to zero.

For an absolute moment error δ the possible and robust energetic thresholds
in squared cosine differ by 2 B δ / E. An energetic test alone gives no
guarantee of arrival. For a uniform absolute cosine the measure below is a
fraction of incoming directions, without flux weighting.

## ii. Key results

- `cone_possible` and `cone_robust` characterize the two error quantifiers.
- `cone_measure` evaluates the angular fraction for a threshold in the unit interval.
- `Motion.second_cone` restricts pitch for a particle actually reaching the throat.

## iii. Table of contents

- A. Energetic thresholds
- B. Lorentz trajectories

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics.
  [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public noncomputable section

namespace Plasma.Gyro

open Matrix MeasureTheory Set

/-!

## A. Energetic thresholds

-/

/-- Initial magnetic moment from energy, launch strength and pitch cosine. -/
def pitchMoment (E B q : ℝ) := E * (1 - q ^ 2) / B

/-- Threshold in squared pitch cosine for signed moment change `d`. -/
def coneCut (E B H U d : ℝ) := 1 - B / H * (1 - U / E) + B * d / E

variable {E B H U q δ : ℝ}

/-- Equality is marginal contact with zero parallel energy. -/
lemma cone_test (he : 0 < E) (hb : 0 < B) (hh : 0 < H) (d : ℝ) :
    H * (pitchMoment E B q + d) + U ≤ E ↔ coneCut E B H U d ≤ q ^ 2 := by
  unfold pitchMoment coneCut
  field_simp
  constructor <;> intro h <;> linarith

/-- Some admissible change leaves enough energy exactly above the lower threshold. -/
lemma cone_possible (he : 0 < E) (hb : 0 < B) (hh : 0 < H) (hd : 0 ≤ δ) :
    (∃ d, |d| ≤ δ ∧ H * (pitchMoment E B q + d) + U ≤ E) ↔
      coneCut E B H U (-δ) ≤ q ^ 2 := by
  rw [← cone_test he hb hh]
  constructor
  · rintro ⟨d, h, ha⟩
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp h).1 hh.le]
  · exact fun h => ⟨-δ, by simp [abs_of_nonneg hd], h⟩

/-- Every admissible change leaves enough energy exactly above the upper threshold. -/
lemma cone_robust (he : 0 < E) (hb : 0 < B) (hh : 0 < H) (hd : 0 ≤ δ) :
    (∀ d, |d| ≤ δ → H * (pitchMoment E B q + d) + U ≤ E) ↔
      coneCut E B H U δ ≤ q ^ 2 := by
  rw [← cone_test he hb hh]
  constructor
  · exact fun h => h δ (abs_of_nonneg hd).le
  · intro h d ha
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp ha).2 hh.le]

/-- The uncertainty width shrinks inversely with energy for fixed absolute error. -/
lemma cone_width (E B H U δ : ℝ) :
    coneCut E B H U δ - coneCut E B H U (-δ) = 2 * B * δ / E := by
  unfold coneCut
  ring

/-- Measure of the cone in the uniform absolute cosine coordinate. -/
lemma cone_measure {a : ℝ} (hb : a ≤ 1) :
    volume.real {r : ℝ | r ∈ Icc 0 1 ∧ a ≤ r ^ 2} = 1 - Real.sqrt a := by
  have hs : {r : ℝ | r ∈ Icc 0 1 ∧ a ≤ r ^ 2} = Icc (Real.sqrt a) 1 := by
    ext r
    exact ⟨fun h => ⟨(Real.sqrt_le_iff.mpr ⟨h.1.1, h.2⟩), h.1.2⟩,
      fun h => ⟨⟨(Real.sqrt_nonneg a).trans h.1, h.2⟩, (Real.sqrt_le_iff.mp h.1).2⟩⟩
  have hu : Real.sqrt a ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using hb⟩
  rw [hs, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hu)]

/-!

## B. Lorentz trajectories

-/

variable {b : Vec → Vec} {k : Vec → ℝ} {ε T S C D L : ℝ} {x v : ℝ → Vec}
    {P : Vec × Vec → ℝ}

/-- The initial pitch of any particle reaching strength H must lie inside
the widened cone, including at the final time of the stability window. -/
lemma Motion.second_cone (h : Motion (b ∘ dilation ε) (k ∘ dilation ε) x v)
    (hε : 0 < ε) (hl : 0 ≤ L) (hs : ε ^ 2 * T ≤ S)
    (hd : ∀ s ∈ Icc 0 T, SecondAt b k P (dilation ε (x s)) (v s))
    (hr : ∀ s ∈ Ico 0 T, |fderiv ℝ P (dilation ε (x s), v s) (v s, 0)| ≤ L)
    (hq : ∀ s ∈ Icc 0 T, |correction b k (dilation ε (x s)) (v s)| ≤ C)
    (hp : ∀ s ∈ Icc 0 T, |P (dilation ε (x s), v s)| ≤ D)
    {t : ℝ} (ht : t ∈ Icc 0 T) (he : 0 < E) (hb : 0 < B) (hh : 0 < H)
    (hv : v 0 ⬝ᵥ v 0 = 2 * E) (ha : (v 0 ⬝ᵥ b (dilation ε (x 0))) ^ 2 = 2 * E * q ^ 2)
    (hi : k (dilation ε (x 0)) = B⁻¹) (hf : k (dilation ε (x t)) = H⁻¹) :
    coneCut E B H 0 (-(ε * (2 * C + L * S) + 2 * ε ^ 2 * D)) ≤ q ^ 2 := by
  have hm := (abs_le.mp (h.second_stability hε hl hs hd hr hq hp ht)).1
  have hz : moment b k (dilation ε (x 0)) (v 0) = pitchMoment E B q := by
    rw [moment, pitchMoment, hi, hv, ha]
    ring
  rw [hz, moment, hf, h.energy_eq t, hv] at hm
  rw [← cone_test he hb hh, add_zero, ← le_div_iff₀' hh, div_eq_inv_mul]
  linarith [mul_nonneg (inv_nonneg.mpr hh.le) (sq_nonneg (v t ⬝ᵥ b (dilation ε (x t))))]

end Plasma.Gyro
