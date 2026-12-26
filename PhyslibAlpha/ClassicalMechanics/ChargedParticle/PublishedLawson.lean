/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module


public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.FuelCertificates
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!

# Lawson minima with radiation on the published fit domains

Three positive net heating maxima give attained global minima of the confinement product.

## i. Overview

Use a common electron and ion temperature, full deposition of charged energy,
equal ion fractions for unlike fuels and the two primary branches for pure D-D.
Only residual confinement loss and a classical square-root radiation term are
included. The illustrative radiation coefficient is 0.3333 before charge and
heat capacity factors. No relativistic correction or radiative trapping is included.

The product is total ion density times confinement time in units of 10²⁰ s/m³.
The bounds hold on the entire stated temperature range of each analytical fit.
They do not include the uncertainty of the fits themselves. The older peak
models and their all-temperature extrema are separate calculations.

## ii. Key results

- `fit_continuous` proves continuity from the same cells used for rate bounds.
- `tritium_minimum`, `deuterium_minimum` and `helium_minimum` certify attainment
  and rational bounds, with a common temperature for both D-D channels.

## iii. Table of contents

- A. Continuity from a cover
- B. Attainment
- C. Fuel minima

## iv. References

* S. Atzeni and J. Meyer-ter-Vehn, The Physics of Inertial Fusion, table 1.3,
  page 19. [ref: atzeni_2004_inertial_fusion] Radiation is a separate model input.
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.DirectConverter

open Real Set

/-!

## A. Continuity from a cover

-/

lemma correction_continuous (P : RateCorrection) :
    Continuous (fun T : ℝ => correctionValue P (10000 * T)) := by
  unfold correctionValue realCubic
  fun_prop

lemma cell_continuous {F : ThermalFit} {r target l : ℕ} {c : FitCell} {T : ℝ}
    (hc : checkCell F r target l c = true)
    (hl : (l : ℝ) ≤ 10000 * T) (hh : 10000 * T ≤ c.stop) :
    ContinuousAt (fitNet F r) T := by
  simp only [checkCell, Bool.and_eq_true, Nat.ble_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨h₁, _⟩, hp⟩, hq⟩, _⟩, _⟩, _⟩ := hc
  have ht : 0 < T := by
    have : (1 : ℝ) ≤ l := by exact_mod_cast h₁
    linarith
  have hb := (fit_shape_bounds F.bottom hq hl hh).1
  have hd := lt_of_lt_of_le (Nat.cast_pos.mpr (show 0 < correctionBound F.bottom l c.stop
    from hq)) hb
  obtain ⟨hq', hs⟩ := shape_lower F hl hh hp hq
  have hp' : 0 < correctionBound F.top l c.stop := hp
  have hz : 0 < fitShape F T := lt_of_lt_of_le (by positivity) hs
  have hz' : ContinuousAt (fitShape F) T :=
    (correction_continuous F.top).continuousAt.div
      (correction_continuous F.bottom).continuousAt hd.ne'
  have ha : ContinuousAt (fitArgument F) T := by
    unfold fitArgument
    apply ContinuousAt.rpow_const
    · fun_prop (disch := positivity)
    · exact Or.inr (by norm_num)
  have hc' : ContinuousAt (fun t => (t ^ F.degree * fitShape F t ^ 5) ^ ((6 : ℝ)⁻¹)) T :=
    ((continuousAt_id.pow _).mul (hz'.pow _)).rpow_const (Or.inr (by norm_num))
  unfold fitNet thermalYield
  exact (continuousAt_const.mul ha.neg.rexp |>.div hc' (by dsimp; positivity)).sub
    (continuousAt_const.div continuousAt_id.sqrt (sqrt_pos.mpr ht).ne')

lemma cover_continuous {F : ThermalFit} {r target l h : ℕ} {cs : List FitCell} {T : ℝ}
    (hc : checkCover F r target h l cs = true) (hne : cs ≠ [])
    (hl : (l : ℝ) ≤ 10000 * T) (hh : 10000 * T ≤ h) :
    ContinuousAt (fitNet F r) T := by
  induction cs generalizing l with
  | nil => exact (hne rfl).elim
  | cons c cs ih =>
    rw [checkCover, Bool.and_eq_true] at hc
    rcases le_total (10000 * T) (c.stop : ℝ) with ht | ht
    · exact cell_continuous hc.1 hl ht
    by_cases hn : cs = []
    · subst cs
      have he := hc.2
      simp only [checkCover, Bool.and_eq_true, Nat.ble_eq] at he
      exact cell_continuous hc.1 hl (hh.trans (by exact_mod_cast he.1))
    exact ih hc.2 hn ht

lemma fit_continuous {F : ThermalFit} {r target l h : ℕ} {cs : List FitCell} {a b : ℝ}
    (hc : checkCover F r target h l cs = true) (hne : cs ≠ [])
    (hl : (l : ℝ) ≤ 10000 * a) (hh : 10000 * b ≤ h) :
    ContinuousOn (fitNet F r) (Icc a b) := by
  intro T ht
  exact (cover_continuous hc hne (T := T) (by linarith [ht.1])
    (by linarith [ht.2])).continuousWithinAt

/-!

## B. Attainment

-/

/-- Products attaining at least thermal balance anywhere on K, for net yield Y.
The condition 1 ≤ z Y(T) expresses that heating covers residual transport. -/
def thermalProducts (Y : ℝ → ℝ) (K : Set ℝ) : Set ℝ :=
  {z | 0 < z ∧ ∃ T ∈ K, 1 ≤ z * Y T}

/-- A uniform upper bound and a positive witness bracket the attained minimum. -/
lemma thermal_minimum {Y : ℝ → ℝ} {a b t L U : ℝ} (hc : ContinuousOn Y (Icc a b))
    (hu : ∀ T ∈ Icc a b, Y T ≤ U) (ht : t ∈ Icc a b) (hl : L ≤ Y t) (hp : 0 < L) :
    ∃ z ∈ Icc (1 / U) (1 / L), IsLeast (thermalProducts Y (Icc a b)) z := by
  obtain ⟨T, hT, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨_, ht⟩ hc
  have he : L ≤ Y T := hl.trans (hm ht)
  have hy := hp.trans_le he
  refine ⟨1 / Y T, ⟨one_div_le_one_div_of_le hy (hu T hT),
    one_div_le_one_div_of_le hp he⟩, ⟨by positivity, T, hT, ?_⟩, ?_⟩
  · rw [div_mul_cancel₀ _ hy.ne']
  · rintro z ⟨hz, t', ht', hn⟩
    exact (div_le_iff₀ hy).mpr (hn.trans (mul_le_mul_of_nonneg_left (hm ht') hz.le))

/-!

## C. Fuel minima

-/

/-- Both branches at the same temperature with a single radiation charge. -/
def deuteriumNet (T : ℝ) : ℝ :=
  fitNet protonFit 0 T + fitNet neutronFit 0 T - 0.1111 / √T

lemma tritium_minimum :
    ∃ z ∈ Icc (1 / (0.644 : ℝ)) (1 / 0.637),
      IsLeast (thermalProducts (fitNet tritiumFit 111100) (Icc 0.2 100)) z :=
  thermal_minimum (fit_continuous tritium_checked (by intro h; cases h)
    (by norm_num) (by norm_num)) tritium_bounds.1 (by norm_num) tritium_bounds.2 (by norm_num)

lemma helium_minimum :
    ∃ z ∈ Icc (1 / (0.179 : ℝ)) (1 / 0.177),
      IsLeast (thermalProducts (fitNet heliumFit 333300) (Icc 0.5 190)) z :=
  thermal_minimum (fit_continuous helium_checked (by intro h; cases h)
    (by norm_num) (by norm_num)) helium_bounds.1 (by norm_num) helium_bounds.2 (by norm_num)

lemma deuterium_minimum :
    ∃ z ∈ Icc (1 / (0.00771 : ℝ)) (1 / 0.00765),
      IsLeast (thermalProducts deuteriumNet (Icc 0.2 100)) z := by
  have hc : ContinuousOn (fitNet protonFit 0) (Icc 0.2 100) :=
    fit_continuous proton_checked (by intro h; cases h) (by norm_num) (by norm_num)
  have hd : ContinuousOn (fitNet neutronFit 0) (Icc 0.2 100) :=
    fit_continuous neutron_checked (by intro h; cases h) (by norm_num) (by norm_num)
  have hs : √(100 : ℝ) = 10 := by rw [sqrt_eq_iff_eq_sq] <;> norm_num
  apply thermal_minimum (t := 100) _ _ (by norm_num) _ (by norm_num)
  · exact (hc.add hd).sub (continuousOn_const.div continuousOn_id.sqrt
      (fun T ht => (sqrt_pos.mpr (by linarith [ht.1] : 0 < T)).ne'))
  · intro T ht
    have he : (0.1111 : ℝ) / 10 ≤ 0.1111 / √T :=
      div_le_div_of_nonneg_left (by norm_num) (sqrt_pos.mpr (by linarith [ht.1]))
        ((sqrt_le_sqrt ht.2).trans hs.le)
    unfold deuteriumNet
    linarith [proton_bounds.1 T ht, neutron_bounds.1 T ht]
  · rw [deuteriumNet, hs]
    linarith [proton_bounds.2, neutron_bounds.2]

end ClassicalMechanics.DirectConverter
