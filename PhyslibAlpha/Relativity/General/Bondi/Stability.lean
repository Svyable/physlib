/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Bondi.AngularMemory

/-!
# Uniform stability of angular memory reconstruction

Control the unweighted electric shear using the source on the whole sky.

## i. Overview

Each pole gives a quadratic bound on weighted shear. In the central band
we interpolate the bounds at the two half-angle coordinates x = ±1/2,
using the lower bound on the second derivative. Removing the weight
then gives the same constant at every interior point, even near a pole.
No value of the unweighted shear at a pole is determined by the equation.

## ii. Key results

- `memory_uniform_bound` bounds the shear by a quarter of the source bound.
- `memory_stability` applies this to the difference of two reconstructions.

## iii. Table of contents

- A. One-sided Taylor estimate
- B. Two poles and the central band

## iv. References

* Direct consequence of the vacuum constraint in `Bondi.Memory`.
-/

@[expose] public section

namespace GeneralRelativity.Bondi

open Set

/-!
## A. One-sided Taylor estimate
-/

variable {F H V : ℝ → ℝ} {M x y : ℝ}

private lemma tangent_bound (h : SouthSolution F H V) (hc : Continuous F)
    (hb : ∀ t ∈ Icc (-1) 1, F t ≤ M)
    (hx : x ∈ Icc (-1) 1) (hy : y ∈ Icc (-1) 1) :
    H x ≤ H y + (x - y) * V y + M / 2 * (x - y) ^ 2 := by
  let Z := fun t => H t + (x - t) * V t + M / 2 * ((x - t) * (x - t))
  let G := fun t => (t - x) * (M - F t)
  have hd (t : ℝ) (ht : t ∈ Icc (-1) 1) : HasDerivAt Z (G t) t := by
    have hs := (hasDerivAt_id' t).const_sub x
    have hp := (h.first t ht).add (hs.mul (h.second t ht))
    convert hp.add ((hs.mul hs).const_mul (M / 2)) using 1
    unfold G
    ring
  have hg : Continuous G :=
    (continuous_id.sub continuous_const).mul (continuous_const.sub hc)
  have hi (a b : ℝ) (ha : a ∈ Icc (-1) 1) (hb' : b ∈ Icc (-1) 1) (hab : a ≤ b) :
      (∫ t in a..b, G t) = Z b - Z a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hg.intervalIntegrable _ _)
    rw [uIcc_of_le hab]
    exact fun t ht => hd t ⟨ha.1.trans ht.1, ht.2.trans hb'.2⟩
  have hz : Z x ≤ Z y := by
    rcases le_total x y with hl | hl
    · apply sub_nonneg.mp
      rw [← hi x y hx hy hl]
      exact intervalIntegral.integral_nonneg hl fun t ht =>
        mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr
          (hb t ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩))
    · apply sub_nonpos.mp
      rw [← hi y x hy hx hl]
      rw [← neg_nonneg, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_nonneg hl fun t ht =>
        neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.2)
          (sub_nonneg.mpr (hb t ⟨hy.1.trans ht.1, ht.2.trans hx.2⟩)))
  simpa [Z, pow_two] using hz

private lemma neg_south (h : SouthSolution F H V) :
    SouthSolution (fun t => -F t) (fun t => -H t) (fun t => -V t) :=
  ⟨fun t ht => (h.first t ht).neg, fun t ht => (h.second t ht).neg,
    by simp [h.value], by simp [h.slope]⟩

/-!
## B. Two poles and the central band
-/

private lemma upper_bound (h : SouthSolution F H V) (he : H 1 = 0) (hv : V 1 = 0)
    (hc : Continuous F) (hb : ∀ t ∈ Icc (-1) 1, |F t| ≤ M) (hx : x ∈ Icc (-1) 1) :
    H x ≤ M / 4 * (1 - x ^ 2) := by
  have hm := (abs_nonneg _).trans (hb x hx)
  have hu := fun t ht => (le_abs_self _).trans (hb t ht)
  have hl := fun t ht => (neg_le_abs _).trans (hb t ht)
  have hs (t : ℝ) (ht : t ∈ Icc (-1) 1) :=
    tangent_bound h hc hu ht (show (-1 : ℝ) ∈ Icc (-1) 1 by norm_num)
  have hn (t : ℝ) (ht : t ∈ Icc (-1) 1) :=
    tangent_bound h hc hu ht (show (1 : ℝ) ∈ Icc (-1) 1 by norm_num)
  simp only [h.value, h.slope, he, hv, mul_zero, add_zero, zero_add] at hs hn
  by_cases h₁ : x ≤ -1 / 2
  · have hp := mul_nonneg (mul_nonneg hm (sub_nonneg.mpr hx.1))
      (show 0 ≤ -1 - 3 * x by linarith)
    linarith only [hp, hs x hx]
  by_cases h₂ : 1 / 2 ≤ x
  · have hp := mul_nonneg (mul_nonneg hm (sub_nonneg.mpr hx.2))
      (show 0 ≤ 3 * x - 1 by linarith)
    linarith only [hp, hn x hx]
  have ha : (-1 / 2 : ℝ) ∈ Icc (-1) 1 := by norm_num
  have hb' : (1 / 2 : ℝ) ∈ Icc (-1) 1 := by norm_num
  have ht (t : ℝ) (ht : t ∈ Icc (-1) 1) := tangent_bound (neg_south h) hc.neg hl ht hx
  have ha' := mul_le_mul_of_nonneg_left ((neg_le_neg (hs _ ha)).trans (ht _ ha))
    (show 0 ≤ 1 / 2 - x by linarith)
  have hb'' := mul_le_mul_of_nonneg_left ((neg_le_neg (hn _ hb')).trans (ht _ hb'))
    (show 0 ≤ x + 1 / 2 by linarith)
  linarith only [ha', hb'', mul_nonneg hm (sq_nonneg x)]

/-- Both pole conditions give uniform control even after removing the polar weight. -/
lemma memory_uniform_bound {C : ℝ → ℝ}
    (h : RegularMemory F (fun t => (1 - t ^ 2) * C t))
    (hc : Continuous F) (hb : ∀ t ∈ Icc (-1) 1, |F t| ≤ M)
    (hx : x ∈ Ioo (-1) 1) : |C x| ≤ M / 4 := by
  obtain ⟨V, hs, he, hv⟩ := h
  have ht := Ioo_subset_Icc_self hx
  have hu := upper_bound hs he hv hc hb ht
  have hl := upper_bound (neg_south hs) (by simp [he]) (by simp [hv]) hc.neg
    (M := M) (fun t h' => by simpa using hb t h') ht
  have hp : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, mul_comm _ (M / 4)]
  exact abs_le.mpr ⟨by linarith only [hl], hu⟩

/-- Errors in a compatible source propagate with a factor of at most one quarter. -/
lemma memory_stability {G C D : ℝ → ℝ}
    (hf : RegularMemory F (fun t => (1 - t ^ 2) * C t))
    (hg : RegularMemory G (fun t => (1 - t ^ 2) * D t))
    (hc : Continuous (fun t => F t - G t))
    (hb : ∀ t ∈ Icc (-1) 1, |F t - G t| ≤ M)
    (hx : x ∈ Ioo (-1) 1) : |C x - D x| ≤ M / 4 := by
  obtain ⟨V, hs, he, hv⟩ := hf
  obtain ⟨W, ht, hk, hw⟩ := hg
  refine memory_uniform_bound (C := fun t => C t - D t) ?_ hc hb hx
  simp only [mul_sub]
  exact ⟨fun t => V t - W t, ⟨fun t h => (hs.first t h).sub (ht.first t h),
    fun t h => (hs.second t h).sub (ht.second t h), by rw [hs.value, ht.value, sub_zero],
    by rw [hs.slope, ht.slope, sub_zero]⟩, by rw [he, hk, sub_zero],
    by rw [hv, hw, sub_zero]⟩

end GeneralRelativity.Bondi
