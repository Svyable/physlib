/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.ResetBisection

/-!
# Certified reset brackets
Two tests of the slack and marginal enclose the optimizer and the rate.

## i. Overview
An auxiliary rate on either side of a trial quotient permits verification
using strict inequalities only. The stationarity equation converts the
resulting spectral bracket into a lower rate certificate.

## ii. Key results
* `bracket_left` and `bracket_right` locate the large eigenvalue.
* `bracket_rate` converts a spectral enclosure to a rate floor.

## iii. Table of contents
* A. Spectral bounds
* B. Rate bounds

## iv. References
Uses the comparison principle in ResetContact.
-/

@[expose] public section
open Real
namespace QuantumRelaxation.UniformReset
variable {u t s x y a b : ℝ}

/-! ## A. Spectral bounds -/

lemma marginal_decreases (hu : 0 < u) (hy : u < y) (hy' : y < 1) (h : t ≤ s) :
    marginal u s y ≤ marginal u t y := by
  have hp := sub_pos.mpr (hy.trans hy')
  have ha := log_pos ((one_lt_div hu).mpr hy)
  have hb := log_neg (div_pos (sub_pos.mpr hy') hp) ((div_lt_one hp).mpr (by linarith))
  unfold marginal slope
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_pos.mpr (hb.trans ha)).le]

lemma bracket_left (hu : 0 < u) (h : Contact u t x) (hy : u < y) (hy' : y < 1)
    (hf : 0 ≤ binarySlack u s y) (hm : marginal u s y ≤ 0) : y ≤ x := by
  have hz := trial_zero hu hy hy'
  rw [slack_change u s (trialRate u y) y,hz,zero_add] at hf
  have ht := sub_nonneg.mp (nonneg_of_mul_nonneg_left hf (binaryEntropy_pos hu hy hy'))
  exact le_of_not_gt fun hl =>
    ((marginal_decreases hu hy hy' ht).trans hm).not_gt ((marginal_sign hu h hy hy' hz).2 hl)

lemma bracket_right (hu : 0 < u) (h : Contact u t x) (hy : u < y) (hy' : y < 1)
    (hf : binarySlack u s y ≤ 0) (hm : 0 ≤ marginal u s y) : x ≤ y := by
  have hz := trial_zero hu hy hy'
  rw [slack_change u s (trialRate u y) y,hz,zero_add] at hf
  have ht := sub_nonpos.mp (nonpos_of_mul_nonpos_left hf (binaryEntropy_pos hu hy hy'))
  exact le_of_not_gt fun hl =>
    (hm.trans (marginal_decreases hu hy hy' ht)).not_gt ((marginal_sign hu h hy hy' hz).1 hl)

/-! ## B. Rate bounds -/

lemma trial_upper (hu : 0 < u) (h : Contact u t x) (hy : u < y) (hy' : y < 1)
    (hf : binarySlack u s y < 0) : t < s := by
  have hp : 0 ≤ binarySlack u t y := by
    by_cases he : y = x
    · rw [he,h.2.2.2.1]
    exact (contact_positive hu h hy hy' he).le
  rw [slack_change u t s y] at hp
  exact sub_pos.mp (pos_of_mul_pos_left (by linarith only [hf,hp] :
    0 < (s-t)*binaryEntropy u y) (binaryEntropy_pos hu hy hy').le)

lemma bracket_rate (hu : 0 < u) (h : Contact u t x) (ha : a ≤ x) (hb : x ≤ b)
    (hb' : b < 1) (hs : 1 < s)
    (hf : (s-1)*(log (b/u)-log ((1-b)/(1-u)))*(b*(1-a)) < a-u) : s < t := by
  have hx := h.2.1
  have hx' := h.2.2.1
  have hp := hu.trans hx
  have hv := sub_pos.mpr (hx.trans hx')
  have hw := sub_pos.mpr hx'
  have hd : 0 < x*(1-x) := mul_pos hp hw
  have hl := log_le_log (div_pos hp hu) (div_le_div_of_nonneg_right hb hu.le)
  have hr := log_le_log (div_pos (sub_pos.mpr hb') hv)
    (div_le_div_of_nonneg_right (sub_le_sub_left hb 1) hv.le)
  have hm := mul_le_mul hb (sub_le_sub_left ha 1) hw.le (hp.le.trans hb)
  have hv' := log_pos ((one_lt_div hu).mpr hx)
  have hn := log_neg (div_pos hw hv) ((div_lt_one hv).mpr (by linarith))
  have he : (s-1)*(log (x/u)-log ((1-x)/(1-u)))*(x*(1-x)) < x-u :=
    lt_of_le_of_lt (mul_le_mul
      (mul_le_mul_of_nonneg_left (sub_le_sub hl hr) (sub_pos.mpr hs).le)
      hm hd.le (mul_nonneg (sub_pos.mpr hs).le (by linarith only [hl,hr,hv',hn])))
      (hf.trans_le (sub_le_sub_right ha u))
  have hi : (1-u)/(1-x)-u/x = (x-u)/(x*(1-x)) := by field_simp; ring
  have hk := (lt_div_iff₀ hd).mpr he
  rw [← hi] at hk
  have hj : 0 < marginal u s x := by unfold marginal slope; linarith only [hk]
  exact lt_of_not_ge fun ht => hj.not_ge ((marginal_decreases hu hx hx' ht).trans_eq h.2.2.2.2)

end QuantumRelaxation.UniformReset
