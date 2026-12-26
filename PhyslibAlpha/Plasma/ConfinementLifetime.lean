/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.HelicalExcursion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Confinement lifetime for a single helical mode

## i. Overview

Time counts toroidal circuits. We seek the longest interval of guaranteed survival
over all entry phases with a fixed amplitude, starting a positive distance below
the absorbing outer surface. The exact criterion inverts the growing part of the
chord and treats contact at the maximum as a loss.

For an additive error in radial drift we also give a sharp test over a class of
residuals. The envelope is evaluated at a common time, since the largest chord
and the largest accumulated error need not occur together.

## ii. Key results

- `resonant_lifetime` gives linear escape at resonance.
- `detuned_lifetime` gives the first contact time when the wall is reachable.
- `confined_forever_iff` identifies the strict threshold for eternal confinement.
- `robust_iff` allows arbitrary bounded radial velocity errors.
- `projected_centre_bound` controls an additive projected centre correction.

## iii. Table of contents

- A. Exact lifetimes
- B. Drift errors

## iv. References

* L. Spitzer, The Stellarator Concept. [ref: spitzer1958stellarator]
-/

@[expose] public noncomputable section

namespace Plasma.Stellarator

open Cyclotron Set
open scoped Real

/-!

## A. Exact lifetimes

-/

/-- When the mode is stationary along the line, the worst phase drifts at full speed. -/
lemma resonant_lifetime {D L T : ℝ} (hD : 0 < D) (hT : 0 ≤ T) :
    Confined 0 D L T ↔ T < L / D := by
  rw [confined_iff _ _ hD.le hT, lt_div_iff₀ hD]
  simp [helicalPeak]

/-- First possible contact in the detuned, reachable case. -/
def contactTime (ω D L : ℝ) : ℝ :=
  2 * Real.arcsin (L * |ω| / (2 * D)) / |ω|

private lemma peak_lt {ω D L T : ℝ} (hω : ω ≠ 0) (hD : 0 < D) :
    helicalPeak ω D T < L ↔
      Real.sin (min (|ω| * T) π / 2) < L * |ω| / (2 * D) := by
  have hw := abs_pos.mpr hω
  rw [helicalPeak, ite_eq_right hω, reach, norm_one, ← mul_div_assoc, mul_one,
    div_mul_eq_mul_div, div_lt_iff₀ hw, lt_div_iff₀ (mul_pos zero_lt_two hD)]
  ring_nf

/-- The sharp horizon includes the threshold case where the wall is tangent. -/
lemma detuned_lifetime {ω D L T : ℝ} (hω : ω ≠ 0) (hD : 0 < D)
    (hL : 0 < L) (hT : 0 ≤ T) (hr : L * |ω| ≤ 2 * D) :
    Confined ω D L T ↔ T < contactTime ω D L := by
  have hw := abs_pos.mpr hω
  have ha : min (|ω| * T) π / 2 ∈ Icc (-(π / 2)) (π / 2) := by
    have hp := le_min (mul_nonneg hw.le hT) Real.pi_pos.le
    constructor <;> linarith [min_le_right (|ω| * T) π, Real.pi_pos]
  have hb : L * |ω| / (2 * D) ∈ Icc (-1 : ℝ) 1 :=
    ⟨le_trans (by norm_num : (-1 : ℝ) ≤ 0)
      (div_nonneg (mul_nonneg hL.le hw.le) (mul_pos zero_lt_two hD).le),
      (div_le_one (mul_pos zero_lt_two hD)).mpr hr⟩
  rw [confined_iff _ _ hD.le hT, peak_lt hω hD, ← Real.lt_arcsin_iff_sin_lt ha hb,
    div_lt_iff₀ zero_lt_two, min_lt_iff, contactTime, lt_div_iff₀ hw]
  have he := Real.arcsin_le_pi_div_two (L * |ω| / (2 * D))
  constructor
  · rintro (h | h) <;> linarith
  · intro h
    left
    linarith

/-- A wall at the full chord length is reached. A strictly larger one is safe. -/
lemma confined_forever_iff {ω D L : ℝ} (hω : ω ≠ 0) (hD : 0 < D) (hL : 0 < L) :
    (∀ T, 0 ≤ T → Confined ω D L T) ↔ 2 * D < L * |ω| := by
  constructor
  · intro h
    by_contra! hr
    have ht : 0 ≤ contactTime ω D L :=
      div_nonneg (mul_nonneg zero_le_two (Real.arcsin_nonneg.mpr
        (div_nonneg (mul_nonneg hL.le (abs_nonneg _)) (mul_pos zero_lt_two hD).le)))
        (abs_nonneg _)
    exact lt_irrefl _ ((detuned_lifetime hω hD hL ht hr).mp (h _ ht))
  · intro h T ht
    rw [confined_iff _ _ hD.le ht, peak_lt hω hD]
    exact (Real.sin_le_one _).trans_lt ((one_lt_div (mul_pos zero_lt_two hD)).mpr h)

/-!

## B. Drift errors

-/

/-- Confinement under every radial velocity perturbation bounded by `ε`. -/
def Robust (ω D ε L T : ℝ) : Prop :=
  ∀ v : ℂ, ‖v‖ = D → ∀ r e : ℝ → ℝ, (∀ s, HasDerivAt r ((spin ω s * v).re + e s) s) →
    (∀ s ∈ Ico 0 T, |e s| ≤ ε) → ∀ t ∈ Icc 0 T, r t - r 0 < L

/-- Exact robust test. The sharp outward error and the chord must use the same time. -/
lemma robust_iff {ω D ε L T : ℝ} (hD : 0 ≤ D) (hε : 0 ≤ ε) :
    Robust ω D ε L T ↔ ∀ t ∈ Icc 0 T, ‖response ω t‖ * D + ε * t < L := by
  constructor
  · intro h t ht
    obtain ⟨v, hv, he⟩ := align_response ω t hD
    have hm := h v hv (fun s => excursion ω v s + ε * s) (fun _ => ε)
      (fun s => (hasDerivAt_excursion ω v s).add (hasDerivAt_const_mul (x := s) ε))
      (fun _ _ => (abs_of_nonneg hε).le) t ht
    simpa only [excursion_zero, mul_zero, add_zero, sub_zero, he] using hm
  · intro h v hv r e hr hb t ht
    have ha := excursion_error ht.1 hr (fun s => hasDerivAt_const_mul (x := s) ε)
      (fun s hs => hb s ⟨hs.1, hs.2.trans_le ht.2⟩)
    have hc : excursion ω v t ≤ ‖response ω t‖ * D := by
      unfold excursion
      exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul, hv])
    linarith [le_trans (le_abs_self _) ha, h t ht]

/-- At resonance the sharp worst-case speed is the sum of both amplitudes. -/
lemma robust_resonance {D ε L T : ℝ} (hD : 0 < D) (hε : 0 ≤ ε) (hT : 0 ≤ T) :
    Robust 0 D ε L T ↔ T < L / (D + ε) := by
  have hp := add_pos_of_pos_of_nonneg hD hε
  rw [robust_iff hD.le hε, lt_div_iff₀ hp]
  have he (s : ℝ) (hs : 0 ≤ s) : ‖response 0 s‖ * D + ε * s = s * (D + ε) := by
    simp [response, abs_of_nonneg hs]
    ring
  constructor
  · intro h
    rw [← he T hT]
    exact h T (right_mem_Icc.mpr hT)
  · intro h s hs
    rw [he s hs.1]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs.2 hp.le) h

/-- If the correction is an additive projection of a planar centre displacement,
the reciprocal-frequency gradient gives a bound on the combined excursion. -/
lemma projected_centre_bound {Ω κ : ℂ → ℝ} {x v : ℝ → ℂ} {G t : ℝ}
    (h : Motion Ω x v) (hi : ∀ s, κ (x s) * Ω (x s) = 1)
    (hd : ∀ s, DifferentiableAt ℝ κ (x s)) (ht : 0 ≤ t)
    (hg : ∀ s ∈ Ico 0 t, ‖fderiv ℝ κ (x s)‖ ≤ G) (ω : ℝ) (u : ℂ) :
    excursion ω u t + (centre κ x v t - centre κ x v 0).re ≤
      ‖response ω t‖ * ‖u‖ + G * ‖v 0‖ ^ 2 * t := by
  apply add_le_add
  · exact (Complex.re_le_norm _).trans_eq (norm_mul _ _)
  · exact (Complex.re_le_norm _).trans (h.gradient_bound hi hd ht hg)

end Plasma.Stellarator
