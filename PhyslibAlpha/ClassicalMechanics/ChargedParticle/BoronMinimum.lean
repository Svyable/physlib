/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.BoronBalance
public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.PublishedLawson
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!

# Attainment and strict onset for classical proton-boron balance

## i. Overview

Can minimizing sequences escape to pure fuel? A quadratic bound on heating
forces every viable mixture into a compact interval. Optimizing reciprocal
confinement there gives a temperature and a positive mixture attaining exact
balance at the global threshold. Strict surplus starts immediately above it.

Use the illustrative classical radiation coefficient 0.3333, common temperature
and full charged deposition of `BoronBalance`. The result is specific to that
radiation law. The relativistic correction changes the conclusion.

## ii. Key results

- `boron_viable_ratio` excludes all ratios outside the open interval (8, 16).
- `boron_minimum` gives attainment and characterizes strict burn at every product.
- `boron_optimal_ratio` forces the mixture at a minimizing temperature.

## iii. Table of contents

- A. Compactness of the search
- B. Attainment
- C. Boundary composition

## iv. References

* S. Atzeni and J. Meyer-ter-Vehn, The Physics of Inertial Fusion, page 19,
  equation 1.65 and table 1.3. [ref: atzeni_2004_inertial_fusion]
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.DirectConverter

open Real Set

/-!

## A. Compactness of the search

-/

lemma boron_viable_ratio {T r : ℝ} (ht : T ∈ boronRange) (hr : 0 < r)
    (hs : 0 < boronSurplus 0.3333 T r) : r ∈ Ioo (8 : ℝ) 16 := by
  have hu := mul_le_mul_of_nonneg_left (boron_cap ht) hr.le
  unfold boronSurplus at hs
  constructor
  · linarith only [hs, hu, sq_nonneg (r - 8)]
  · linarith only [hs, hu, sq_nonneg (r - 16)]

/-- Reciprocal product at balance as a function of temperature and ratio. -/
def boronYield (p : ℝ × ℝ) : ℝ :=
  boronSurplus 0.3333 p.1 p.2 / (3 * (p.2 + 1) * (p.2 + 3) * √p.1)

lemma boron_yield_continuous :
    ContinuousOn boronYield (boronRange ×ˢ Icc (8 : ℝ) 16) := by
  intro p hp
  have ht : 0 < p.1 := by linarith [hp.1.1]
  have hr : 0 < p.2 := by linarith [hp.2.1]
  have ha : ContinuousAt (fitNet boronFit 0) p.1 :=
    cover_continuous boron_checked (by intro h; cases h)
      (by norm_num; linarith [hp.1.1]) (by norm_num; linarith [hp.1.2])
  have hb : ContinuousAt boronResonance p.1 := by
    unfold boronResonance
    fun_prop (disch := positivity)
  have hc : ContinuousAt boronHeating p.1 := ha.add hb
  have hd : ContinuousAt (fun q : ℝ × ℝ => boronHeating q.1) p :=
    hc.comp (continuous_fst.continuousAt)
  have hf : ContinuousAt (fun q : ℝ × ℝ => q.2) p := continuous_snd.continuousAt
  have hg : ContinuousAt (fun q : ℝ × ℝ => q.1) p := continuous_fst.continuousAt
  apply ContinuousAt.continuousWithinAt
  unfold boronYield boronSurplus
  exact ((hf.mul hd).sub ((continuousAt_const.mul (hf.add continuousAt_const)).mul
    (hf.add continuousAt_const))).div
      (((continuousAt_const.mul (hf.add continuousAt_const)).mul
        (hf.add continuousAt_const)).mul hg.sqrt) (by dsimp; positivity)

lemma boron_burn_iff_yield {T r z : ℝ} (ht : T ∈ boronRange) (hr : 0 < r) :
    BoronBurn 0.3333 T z r ↔ 1 < z * boronYield (T, r) := by
  have ht' : 0 < T := by linarith [ht.1]
  simp only [BoronBurn, boronYield]
  rw [← mul_div_assoc, lt_div_iff₀ (by positivity), one_mul]

/-!

## B. Attainment

-/

/-- The same burn temperature and mixture attain the threshold and give
strict surplus at every larger product. -/
lemma boron_minimum :
    ∃ z ∈ Icc (700 : ℝ) 3400, ∃ T ∈ boronRange, ∃ r ∈ Ioo (8 : ℝ) 16,
      3 * (r + 1) * (r + 3) * √T = z * boronSurplus 0.3333 T r ∧
      (∀ w : ℝ, w ∈ boronProducts 0.3333 ↔ z < w) ∧
      ∀ w : ℝ, z < w → BoronBurn 0.3333 T w r := by
  have h₀ : (295 : ℝ) ∈ boronRange := by norm_num [boronRange]
  have hk : IsCompact (boronRange ×ˢ Icc (8 : ℝ) 16) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨⟨T, r⟩, ⟨ht, hr⟩, hm⟩ := hk.exists_isMaxOn
    ⟨(295, 11), h₀, by norm_num⟩ boron_yield_continuous
  change T ∈ boronRange at ht
  change r ∈ Icc (8 : ℝ) 16 at hr
  have ht' : 0 < T := by linarith [ht.1]
  have hr' : 0 < r := by linarith [hr.1]
  have hw := (boron_burn_iff_yield h₀ (by norm_num : (0 : ℝ) < 11)).mp boron_ratio_witness
  have hy : 0 < boronYield (T, r) :=
    lt_of_lt_of_le (by linarith only [hw] : 0 < boronYield (295, 11))
      (hm (show ((295, 11) : ℝ × ℝ) ∈ boronRange ×ˢ Icc (8 : ℝ) 16 from ⟨h₀, by norm_num⟩))
  let z := 1 / boronYield (T, r)
  have hz : 0 < z := by unfold z; positivity
  have he : 1 = z * boronYield (T, r) := (div_mul_cancel₀ (1 : ℝ) hy.ne').symm
  simp only [boronYield, ← mul_div_assoc] at he
  rw [eq_div_iff (by positivity), one_mul] at he
  have hs := pos_of_mul_pos_right (show 0 < z * boronSurplus 0.3333 T r by
    rw [← he]; positivity) hz.le
  have hburn : ∀ w : ℝ, z < w → BoronBurn 0.3333 T w r := by
    intro w h
    exact (boron_burn_iff_yield ht hr').mpr ((div_lt_iff₀ hy).mp h)
  have iff' : ∀ w : ℝ, w ∈ boronProducts 0.3333 ↔ z < w := by
    intro w
    constructor
    · rintro ⟨hw', t, h₁, s, h₂, h₃⟩
      have ht'' : 0 < t := by linarith [h₁.1]
      have h₄ := (boron_burn_iff_yield h₁ h₂).mp h₃
      unfold BoronBurn at h₃
      have h₅ := boron_viable_ratio h₁ h₂
        (pos_of_mul_pos_right (lt_trans (by positivity) h₃) hw'.le)
      have h₆ : (t, s) ∈ boronRange ×ˢ Icc (8 : ℝ) 16 := ⟨h₁, h₅.1.le, h₅.2.le⟩
      exact (div_lt_iff₀ hy).mpr (h₄.trans_le (mul_le_mul_of_nonneg_left (hm h₆) hw'.le))
    · intro h
      exact ⟨hz.trans h, T, ht, r, hr', hburn w h⟩
  have hl : 700 ≤ z := le_of_not_gt fun h =>
    (lt_irrefl (700 : ℝ)) (boron_floor ((iff' 700).mpr h))
  have hu : z < 3400 := (iff' 3400).mp
    ⟨by norm_num, 295, h₀, 11, by norm_num, boron_ratio_witness⟩
  exact ⟨z, ⟨hl, hu.le⟩, T, ht, r, boron_viable_ratio ht hr' hs, he, iff', hburn⟩

/-!

## C. Boundary composition

-/

lemma quadratic_tangency {a b c r : ℝ} (ha : 0 < a) (hc : 0 < c) (hr : 0 < r)
    (he : a * r ^ 2 + c = b * r) (hn : ¬∃ s : ℝ, 0 < s ∧ a * s ^ 2 + c < b * s) :
    a * r ^ 2 = c := by
  have hb : 0 < b := pos_of_mul_pos_left (show 0 < b * r by rw [← he]; positivity) hr.le
  have hd : b ^ 2 ≤ 4 * a * c := le_of_not_gt fun h =>
    hn ((positive_quadratic ha hc).mpr ⟨hb, h⟩)
  have hs : (a * r ^ 2 + c) ^ 2 ≤ 4 * a * c * r ^ 2 := by
    rw [he, mul_pow]
    exact mul_le_mul_of_nonneg_right hd (sq_nonneg r)
  have h : (a * r ^ 2 - c) ^ 2 = 0 := by
    linarith only [hs, sq_nonneg (a * r ^ 2 - c)]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)

/-- At exact balance with no strict surplus possible, the positive composition
is fixed by the temperature and product. Its square lies strictly below 125,
the value obtained by optimizing radiation per reacting pair alone. -/
lemma boron_optimal_ratio {T r z : ℝ} (ht : T ∈ boronRange) (hr : 0 < r) (hz : 0 < z)
    (he : 3 * (r + 1) * (r + 3) * √T = z * boronSurplus 0.3333 T r)
    (hn : z ∉ boronProducts 0.3333) :
    r ^ 2 = (125 * z * 0.3333 + 9 * √T) / (z * 0.3333 + 3 * √T) ∧ r ^ 2 < 125 := by
  have ht' : 0 < T := by linarith [ht.1]
  have ha : 0 < z * 0.3333 + 3 * √T := by positivity
  have hc : 0 < 125 * z * 0.3333 + 9 * √T := by positivity
  have hd : (z * 0.3333 + 3 * √T) * r ^ 2 = 125 * z * 0.3333 + 9 * √T := by
    apply quadratic_tangency (b := z * (boronHeating T - 30 * 0.3333) - 12 * √T) ha hc hr
    · unfold boronSurplus at he
      linarith only [he]
    · rintro ⟨s, hs, hb⟩
      apply hn
      refine ⟨hz, T, ht, s, hs, ?_⟩
      unfold BoronBurn boronSurplus
      linarith only [hb]
  constructor
  · rw [eq_div_iff ha.ne', mul_comm]
    exact hd
  · refine lt_of_mul_lt_mul_left ?_ ha.le
    linarith only [hd, sqrt_pos.mpr ht']

end ClassicalMechanics.DirectConverter
