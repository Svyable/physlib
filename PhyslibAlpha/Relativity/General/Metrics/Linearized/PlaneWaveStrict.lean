/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import PhyslibAlpha.Relativity.General.Metrics.Linearized.PlaneWaveBound

/-!
# Nonattainment of the plane wave memory bound

Continuous curvature forces strict inequality for a nondegenerate window.

## i. Overview

Equality in the two midpoint estimates would require contact with both
endpoint parabolas. Their signed velocity gaps are monotone. At contact
the tidal curvature must equal opposite extreme values at the same event.

## ii. Key results

- `strain_change_lt` rules out equality for positive duration and peak bound.

## iii. Table of contents

- A. Contact with a bounding parabola
- B. Nonattainment

## iv. References

* Direct calculation for the plane waves defined in `Linearized.PlaneWave`.
-/

@[expose] public section

namespace GeneralRelativity.Metrics.Linearized.PlaneWave

open scoped SpaceTime

open Set Filter Topology

variable {W : PlaneWave} {i j : Fin 3} {a b M : ℝ}

/-!
## A. Contact with a bounding parabola
-/

private lemma signed_remainder (h : ContDiff ℝ 2 W.profile)
    (ht : ∀ t ∈ Ioo a b, |W.tide i j t| ≤ M) {s r t : ℝ}
    (hs : |s| = 1) (hr : r ∈ Icc a b) (hx : t ∈ Ioo a b) (hne : r ≠ t)
    (hz : deriv (W.strain i j) r = 0) :
    s * (W.strain i j t - W.strain i j r) ≤ M * (t - r) ^ 2 := by
  obtain ⟨c, hc, he⟩ := W.strain_remainder i j h hne
  have hct : c ∈ Ioo a b := by
    exact ⟨lt_of_le_of_lt (le_min hr.1 hx.1.le) hc.1,
      lt_of_lt_of_le hc.2 (max_le hr.2 hx.2.le)⟩
  rw [hz, mul_zero, sub_zero] at he
  rw [he, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply (le_abs_self _).trans
  rw [abs_mul, hs, one_mul]
  exact ht c hct

private lemma stationary_extremum {g : ℝ → ℝ} {r m : ℝ}
    (hanti : AntitoneOn g (Icc a b)) (hr : r ∈ Icc a b) (hm : m ∈ Ioo a b)
    (hne : r ≠ m) (he : g r = g m) : IsLocalExtr g m := by
  rcases hne.lt_or_gt with hl | hl
  · right
    filter_upwards [Ioo_mem_nhds hm.1 hm.2, Ioi_mem_nhds hl] with t hx ht'
    exact (hanti hr (Ioo_subset_Icc_self hx) (le_of_lt ht')).trans he.le
  · left
    filter_upwards [Ioo_mem_nhds hm.1 hm.2, Iio_mem_nhds hl] with t hx ht'
    exact he.symm.le.trans (hanti (Ioo_subset_Icc_self hx) hr (le_of_lt ht'))

private lemma contact (h : ContDiff ℝ 2 W.profile)
    (ht : ∀ t ∈ Ioo a b, |W.tide i j t| ≤ M) {s r m : ℝ}
    (hs : |s| = 1) (hr : r ∈ Icc a b) (hm : m ∈ Ioo a b) (hne : r ≠ m)
    (hz : deriv (W.strain i j) r = 0)
    (he : s * (W.strain i j m - W.strain i j r) = M * (m - r) ^ 2) :
    s * W.tide i j m = M := by
  let f := fun t => s * (W.strain i j t - W.strain i j r) - M * (t - r) ^ 2
  let g := fun t => s * deriv (W.strain i j) t - 2 * M * (t - r)
  have hd := W.strain_contDiff i j h
  have hv : ContDiff ℝ 1 (deriv (W.strain i j)) := hd.deriv'
  have hmax : IsLocalMax f m := by
    filter_upwards [Ioo_mem_nhds hm.1 hm.2] with t hx
    apply le_trans _ (sub_nonneg.mpr he.ge)
    by_cases hn : r = t
    · subst t
      simp [f]
    · exact sub_nonpos.mpr (signed_remainder h ht hs hr hx hn hz)
  have hg : HasDerivAt f (g m) m := by
    have hd' := (hd.differentiable (by norm_num) m).hasDerivAt
    convert ((hd'.sub_const (W.strain i j r)).const_mul s).sub
      ((((hasDerivAt_id' m).sub_const r).pow 2).const_mul M) using 1
    all_goals first | rfl | (norm_num [g]; ring)
  have hgm : g m = 0 := hg.deriv.symm.trans hmax.deriv_eq_zero
  have hgr : g r = 0 := by simp [g, hz]
  have hdd (t : ℝ) : HasDerivAt g (s * (2 * W.tide i j t) - 2 * M) t := by
    rw [← W.strain_second i j h t]
    have hh := (hv.differentiable (by norm_num) t).hasDerivAt
    have hu := (hh.const_mul s).sub (((hasDerivAt_id' t).sub_const r).const_mul (2 * M))
    rw [mul_one] at hu
    exact hu
  have hg' : Differentiable ℝ g := fun t => (hdd t).differentiableAt
  have hanti : AntitoneOn g (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hg'.continuous.continuousOn
      hg'.differentiableOn
    rw [interior_Icc]
    intro t hx
    have hl := le_abs_self (s * W.tide i j t)
    rw [abs_mul, hs, one_mul] at hl
    rw [(hdd t).deriv]
    linarith only [hl, ht t hx]
  have hext := stationary_extremum hanti hr hm hne (hgr.trans hgm.symm)
  linarith only [(hdd m).deriv.symm.trans hext.deriv_eq_zero]

/-!
## B. Nonattainment
-/

/-- For positive duration and a positive bound the optimal constant is never attained.
The acceleration would have to take both extreme values at the midpoint. -/
lemma strain_change_lt (h : ContDiff ℝ 2 W.profile) (hab : a < b) (hm : 0 < M)
    (ha : deriv (W.strain i j) a = 0) (hb : deriv (W.strain i j) b = 0)
    (ht : ∀ t ∈ Ioo a b, |W.tide i j t| ≤ M) :
    |W.strain i j b - W.strain i j a| < M * (b - a) ^ 2 / 2 := by
  let m := (a + b) / 2
  have hx : m ∈ Ioo a b := by constructor <;> unfold m <;> linarith
  obtain ⟨s, hs, he⟩ : ∃ s : ℝ, |s| = 1 ∧
      |W.strain i j b - W.strain i j a| = s * (W.strain i j b - W.strain i j a) := by
    rcases le_total 0 (W.strain i j b - W.strain i j a) with hp | hn
    · exact ⟨1, abs_one, by rw [abs_of_nonneg hp, one_mul]⟩
    · exact ⟨-1, by simp, by rw [abs_of_nonpos hn, neg_one_mul]⟩
  have hs' : |-s| = 1 := (abs_neg s).trans hs
  have h₁ : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have h₂ : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  have hl := signed_remainder h ht hs h₁ hx hx.1.ne ha
  have hr := signed_remainder h ht hs' h₂ hx hx.2.ne' hb
  have hv : M * (b - a) ^ 2 / 2 = M * (m - a) ^ 2 + M * (m - b) ^ 2 := by
    unfold m
    ring
  rw [he, hv]
  by_contra! hn
  have hp := contact h ht hs h₁ hx hx.1.ne ha (by linarith only [hl, hr, hn])
  have hq := contact h ht hs' h₂ hx hx.2.ne' hb (by linarith only [hl, hr, hn])
  linarith only [hp, hq, hm]

end GeneralRelativity.Metrics.Linearized.PlaneWave
