/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module


public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.PlasmaResponse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Stability of coupled temperature and heater power

Secant bounds on a temperature interval give a geometric estimate for both states.

## i. Overview

The converter can take a full cycle to react. In a temperature interval, let
cooling have slopes between m and M, and let the deposited return have absolute
slope at most a. When a < m and h M ≤ 1, a power tolerance w times the
temperature tolerance can be chosen with a < w < m. The one-step contraction
factor is the larger of the two component bounds in this scaling.

The result controls simultaneous perturbations in both coordinates for the
sampled model. It requires no differentiability or global continuation of the
slope bounds outside the interval.

## ii. Key results

- `thermal_iterate_bound` gives a geometric bound on both errors.
- `thermal_stable` establishes local asymptotic stability in the product metric.
- `thermal_unique` rules out a second equilibrium within the same interval.

## iii. Table of contents

- A. Incremental response
- B. Stability in the product metric
- C. Uniqueness

## iv. References

* The sampled energy balance is defined in `PlasmaResponse`.
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.DirectConverter

open Filter Topology Set

/-!

## A. Incremental response

-/

/-- Secants of a response curve on a closed temperature interval. -/
def SlopeBand (f : ℝ → ℝ) (l u m M : ℝ) : Prop :=
  ∀ x ∈ Icc l u, ∀ y ∈ Icc l u, ∃ d ∈ Icc m M, f x - f y = d * (x - y)

/-- Local asymptotic stability under independent temperature and power perturbations. -/
def CoupledStable (G : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) : Prop :=
  G z = z ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y, dist y z < δ →
    (∀ n : ℕ, dist (G^[n] y) z < ε) ∧ Tendsto (fun n : ℕ => G^[n] y) atTop (𝓝 z)

/-- Bound on the one-cycle contraction with relative power tolerance w. -/
def thermalRate (h m a w : ℝ) : ℝ := max (1 - h * (m - w)) (a / w)

variable {l u m M a h w T P r : ℝ} {D F : ℝ → ℝ}

lemma thermalRate_bounds (ha : 0 ≤ a) (hw : a < w) (hm : w < m) (hh : 0 < h) :
    thermalRate h m a w ∈ Ico (0 : ℝ) 1 := by
  have hp := ha.trans_lt hw
  exact ⟨le_max_of_le_right (div_nonneg ha hp.le),
    max_lt (sub_lt_self _ (mul_pos hh (sub_pos.mpr hm))) ((div_lt_one hp).mpr hw)⟩

/-- The two components of the updated error in a weighted rectangle. -/
lemma thermal_step_bound (hd : SlopeBand D l u m M)
    (hf : ∀ x ∈ Icc l u, |F x - F T| ≤ a * |x - T|)
    (ht : T ∈ Icc l u) (he : D T = P) (hp : F T = P)
    (ha : 0 ≤ a) (hw : a < w) (hh : 0 < h) (hs : h * M ≤ 1)
    {z : ℝ × ℝ} (hz : z.1 ∈ Icc l u) (hr : 0 ≤ r)
    (hx : |z.1 - T| ≤ r) (hy : |z.2 - P| ≤ w * r) :
    |(thermalStep D F h z).1 - T| ≤ thermalRate h m a w * r ∧
    |(thermalStep D F h z).2 - P| ≤ w * (thermalRate h m a w * r) := by
  obtain ⟨d, ⟨hdm, hdM⟩, hd'⟩ := hd z.1 hz T ht
  have hd0 := sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hdM hh.le).trans hs)
  have hw0 := ha.trans_lt hw
  constructor
  · have hid : (thermalStep D F h z).1 - T =
        (1 - h * d) * (z.1 - T) + h * (z.2 - P) := by
      rw [thermalStep, sub_eq_iff_eq_add.mp hd', he]
      dsimp
      ring
    rw [hid]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg hd0, abs_of_pos hh]
    apply (add_le_add (mul_le_mul_of_nonneg_left hx hd0)
      (mul_le_mul_of_nonneg_left hy hh.le)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) hr)
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdm hh.le) hr]
  · dsimp only [thermalStep]
    rw [← hp]
    apply ((hf z.1 hz).trans (mul_le_mul_of_nonneg_left hx ha)).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hr
    exact (div_le_iff₀' hw0).mp (le_max_right _ _)

/-- Every iterate stays within the validity interval and the two errors decay jointly. -/
lemma thermal_iterate_bound (hd : SlopeBand D l u m M)
    (hf : ∀ x ∈ Icc l u, |F x - F T| ≤ a * |x - T|)
    (he : D T = P) (hp : F T = P) (ha : 0 ≤ a) (hw : a < w) (hm : w < m)
    (hh : 0 < h) (hs : h * M ≤ 1) (hr : 0 ≤ r) (hl : l ≤ T - r) (hu : T + r ≤ u)
    {z : ℝ × ℝ} (hx : |z.1 - T| ≤ r) (hy : |z.2 - P| ≤ w * r) (n : ℕ) :
    |((thermalStep D F h)^[n] z).1 - T| ≤ thermalRate h m a w ^ n * r ∧
    |((thermalStep D F h)^[n] z).2 - P| ≤ w * (thermalRate h m a w ^ n * r) := by
  obtain ⟨hq, hq'⟩ := thermalRate_bounds ha hw hm hh
  induction n with
  | zero => simpa using And.intro hx hy
  | succ n ih =>
    have hs' := mul_le_mul_of_nonneg_right (pow_le_one₀ hq hq'.le (n := n)) hr
    have hbound := abs_le.mp ih.1
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact thermal_step_bound hd hf ⟨by linarith, by linarith⟩ he hp ha hw hh hs
      ⟨by linarith, by linarith⟩ (mul_nonneg (pow_nonneg hq _) hr) ih.1 ih.2

/-!

## B. Stability in the product metric

-/

lemma thermal_stable (hd : SlopeBand D l u m M)
    (hf : ∀ x ∈ Icc l u, |F x - F T| ≤ a * |x - T|)
    (ht : T ∈ Ioo l u) (he : D T = P) (hp : F T = P)
    (ha : 0 ≤ a) (ham : a < m) (hh : 0 < h) (hs : h * M ≤ 1) :
    CoupledStable (thermalStep D F h) (T, P) := by
  obtain ⟨w, hw, hm⟩ := exists_between ham
  have hw0 := ha.trans_lt hw
  obtain ⟨hq, hq'⟩ := thermalRate_bounds ha hw hm hh
  refine ⟨(thermal_fixed_iff _ _ hh _ _).mpr ⟨he, hp⟩, fun ε hε => ?_⟩
  obtain ⟨r, hr, hsmall⟩ := exists_between (lt_min (lt_min (sub_pos.mpr ht.1)
    (sub_pos.mpr ht.2)) (lt_min hε (div_pos hε hw0)))
  obtain ⟨⟨hl, hu⟩, ⟨he', hp'⟩⟩ := (and_congr lt_min_iff lt_min_iff).mp (lt_min_iff.mp hsmall)
  have hmax := max_lt he' ((lt_div_iff₀' hw0).mp hp')
  refine ⟨min r (w * r), lt_min hr (mul_pos hw0 hr), fun z hz => ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hz
  have bound (n : ℕ) : dist ((thermalStep D F h)^[n] z) (T, P) ≤
      thermalRate h m a w ^ n * max r (w * r) := by
    obtain ⟨hx, hy⟩ := thermal_iterate_bound hd hf he hp ha hw hm hh hs hr.le
      (by linarith) (by linarith) (z := z)
      ((le_max_left _ _).trans (hz.le.trans (min_le_left _ _)))
      ((le_max_right _ _).trans (hz.le.trans (min_le_right _ _))) n
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, mul_max_of_nonneg _ _ (pow_nonneg hq _)]
    rw [mul_left_comm w] at hy
    exact max_le_max hx hy
  constructor
  · intro n
    have hpow := mul_le_mul_of_nonneg_right (pow_le_one₀ hq hq'.le (n := n))
      (show 0 ≤ max r (w * r) from le_max_of_le_left hr.le)
    rw [one_mul] at hpow
    exact ((bound n).trans hpow).trans_lt hmax
  · apply tendsto_iff_dist_tendsto_zero.mpr
    have htend := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').mul_const (max r (w * r))
    rw [zero_mul] at htend
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
      (fun _ => dist_nonneg) bound

/-!

## C. Uniqueness

-/

/-- The cooling and return curves can cross at most once in the interval. -/
lemma thermal_unique (hd : SlopeBand D l u m M)
    (hf : ∀ x ∈ Icc l u, |F x - F T| ≤ a * |x - T|)
    (ham : a < m) (ht : T ∈ Icc l u) (he : D T = F T)
    {x : ℝ} (hx : x ∈ Icc l u) (he' : D x = F x) : x = T := by
  obtain ⟨d, hdm, hd'⟩ := hd x hx T ht
  have hb := hf x hx
  rw [← he', ← he, hd', abs_mul] at hb
  by_contra hn
  exact (mul_lt_mul_of_pos_right ((ham.trans_le hdm.1).trans_le (le_abs_self _))
    (abs_pos.mpr (sub_ne_zero.mpr hn))).not_ge hb

end ClassicalMechanics.DirectConverter
