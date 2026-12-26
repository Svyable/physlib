/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Linearized.SpinPacket

/-!
# Uniform decay on the real slice

The displaced complex cone misses every real observation event.

## i. Overview

The squared determinant is a sum of nonnegative terms with a unit constant.
Its modulus controls every coordinate entry. Four numerator factors cancel
four powers of the denominator and leave inverse-radius decay uniformly in time.

## ii. Key results

- `spin_det_ne` excludes real singularities.
- `spinPacket_decay` bounds all five components.

## iii. Table of contents

- A. The displaced cone
- B. Uniform bounds

## iv. References

* Direct derivation using the component conventions in the imported modules.
-/

@[expose] public section

namespace GeneralRelativity.Metrics.Linearized

open scoped SpaceTime

/-!
## A. The displaced cone
-/

noncomputable section

/-- Evaluate on the real Minkowski slice translated by one imaginary time unit. -/
def spinSlice (F : SpinField) (t x y z : ℝ) : Fin 5 → ℂ :=
  F ⟨1, t + z⟩ ⟨y, x⟩ ⟨-y, x⟩ ⟨1, t - z⟩

/-- Uniform inverse-radius decay, including a bound at the origin. -/
def SpinDecay (F : SpinField) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (t x y z : ℝ) (j : Fin 5),
    ‖spinSlice F t x y z j‖ * Real.sqrt (1 + x ^ 2 + y ^ 2 + z ^ 2) ≤ K

/-- Exact modulus of the complex determinant. The final square controls the wave zone. -/
lemma spin_det_sq (t x y z : ℝ) :
    ‖(⟨1, t + z⟩ : ℂ) * ⟨1, t - z⟩ - ⟨y, x⟩ * ⟨-y, x⟩‖ ^ 2 =
      1 + 2 * (t ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) + (x ^ 2 + y ^ 2 + z ^ 2 - t ^ 2) ^ 2 := by
  simp [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- Every real event lies in the domain of the vacuum equations. -/
lemma spin_det_ne (t x y z : ℝ) :
    (⟨1, t + z⟩ : ℂ) * ⟨1, t - z⟩ - ⟨y, x⟩ * ⟨-y, x⟩ ≠ 0 := by
  intro h
  have he := spin_det_sq t x y z
  rw [h, norm_zero] at he
  have hp : 0 ≤ 2 * (t ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) +
      (x ^ 2 + y ^ 2 + z ^ 2 - t ^ 2) ^ 2 := by positivity
  linarith

private lemma spin_pair_bound {a b : ℂ} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r)
    (p q : ℂ) : ‖a * p + b * q‖ ≤ r * (‖p‖ + ‖q‖) := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, mul_add]
  gcongr

/-!
## B. Uniform bounds
-/

private lemma packet_bound (A B C D p q : ℂ) (j : Fin 5) (h : A * D - B * C ≠ 0)
    (ha : ‖A‖ ≤ ‖A * D - B * C‖) (hb : ‖B‖ ≤ ‖A * D - B * C‖)
    (hc : ‖C‖ ≤ ‖A * D - B * C‖) (hd : ‖D‖ ≤ ‖A * D - B * C‖) :
    ‖spinPacket p q A B C D j‖ * ‖A * D - B * C‖ ≤ (‖p‖ + ‖q‖) ^ 4 := by
  have hn := norm_pos_iff.mpr h
  unfold spinPacket
  rw [norm_div, norm_mul, norm_pow, norm_pow, norm_pow, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  have hu := spin_pair_bound ha hb p q
  have hv := spin_pair_bound hc hd p q
  calc
    _ ≤ (‖A * D - B * C‖ * (‖p‖ + ‖q‖)) ^ (4 - j.val) *
          (‖A * D - B * C‖ * (‖p‖ + ‖q‖)) ^ j.val * ‖A * D - B * C‖ := by gcongr
    _ = _ := by
      rw [← pow_add, Nat.sub_add_cancel (show j.val ≤ 4 by omega)]
      ring

/-- The decay estimate holds uniformly in time and for every polarization. -/
lemma spinPacket_decay (p q : ℂ) : SpinDecay (spinPacket p q) := by
  refine ⟨(‖p‖ + ‖q‖) ^ 4, by positivity, ?_⟩
  intro t x y z j
  let r := ‖(⟨1, t + z⟩ : ℂ) * ⟨1, t - z⟩ - ⟨y, x⟩ * ⟨-y, x⟩‖
  have hr : 0 ≤ r := norm_nonneg _
  have hh : 1 + 2 * (t ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) ≤ r ^ 2 := by
    unfold r
    rw [spin_det_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hl : Real.sqrt (1 + x ^ 2 + y ^ 2 + z ^ 2) ≤ r := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨hr, by nlinarith⟩
  refine (mul_le_mul_of_nonneg_left hl (norm_nonneg _)).trans
    (packet_bound _ _ _ _ p q j (spin_det_ne t x y z) ?_ ?_ ?_ ?_)
  all_goals
    apply le_of_sq_le_sq _ hr
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num
    nlinarith [sq_nonneg (t - z), sq_nonneg (t + z)]

end

end GeneralRelativity.Metrics.Linearized
