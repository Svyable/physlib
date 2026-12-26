/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.NonuniformCentre
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Ring

/-!

# Sharp radial excursion of a helical drift

## i. Overview

In straight field-line coordinates let time count toroidal circuits, with poloidal
advance four times the sector rotation. A single radial Fourier mode with integers
`m,n` then has angular frequency `2π (4mα - n)`. Its complex amplitude includes the
entry phase. The radial coordinate measures outward displacement from its initial
surface. This is a reduced drift equation with prescribed angular motion.

We integrate the radial rate by projecting the uniform Lorentz chord onto the real
axis. At exact resonance the primitive is linear. Maximizing over entry phases
aligns the chord with the outward direction, so the bound detects even grazing hits.

## ii. Key results

- `mode_along_line` evaluates a spatial harmonic on the lifted line.
- `excursion_error` propagates a variable error in radial velocity.
- `attains_peak` constructs an extremal phase and observation time.
- `confined_iff` characterizes confinement for every phase and every exact solution.

## iii. Table of contents

- A. Reduced helical equation
- B. Sharp all-phase envelope

## iv. References

* L. Spitzer, The Stellarator Concept. [ref: spitzer1958stellarator]
-/

@[expose] public noncomputable section

namespace Plasma.Stellarator

open Cyclotron Set
open scoped Real

/-!

## A. Reduced helical equation

-/

/-- Frequency seen on a line with sector rotation `α`, in radians per circuit. -/
def detuning (m n : ℤ) (α : ℝ) : ℝ := 2 * π * (m * (4 * α) - n)

/-- The poloidal projection after one circuit agrees with the four-sector map. -/
lemma line_return (α : ℝ) (θ : UnitAddCircle) :
    (FreeStreaming.flow 1 (4 * α, θ)).2 = circuit α θ := by
  simpa using FreeStreaming.flow_eq_circuit (one_ne_zero : (1 : ℝ) ≠ 0) α θ

/-- Evaluate the spatial phase on the lifted poloidal and toroidal coordinates. -/
lemma mode_along_line (m n : ℤ) (α t : ℝ) :
    spin (2 * π) (m * (4 * α * t) - n * t) = spin (detuning m n α) t := by
  have he : 2 * π * (m * (4 * α * t) - n * t) = detuning m n α * t := by
    unfold detuning
    ring
  unfold spin
  rw [he]

/-- Integral of the complex mode of unit amplitude from zero to `t`. -/
def response (ω t : ℝ) : ℂ :=
  if ω = 0 then (t : ℂ) else (orbit ω t (1, 0)).2

lemma hasDerivAt_response (ω t : ℝ) :
    HasDerivAt (response ω) (spin ω t) t := by
  by_cases h : ω = 0
  · subst ω
    unfold response
    simpa [spin] using (hasDerivAt_id' t).ofReal_comp
  · have hd := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_orbit h (1, 0) t)
    change HasDerivAt (fun s => (orbit ω s (1, 0)).2) (spin ω t * 1) t at hd
    rw [mul_one] at hd
    unfold response
    simpa only [ite_eq_right h] using hd

/-- Radial displacement with complex amplitude `v`. -/
def excursion (ω : ℝ) (v : ℂ) (t : ℝ) : ℝ := (response ω t * v).re

lemma excursion_zero (ω : ℝ) (v : ℂ) : excursion ω v 0 = 0 := by
  simp [excursion, response, orbit_zero]

lemma hasDerivAt_excursion (ω : ℝ) (v : ℂ) (t : ℝ) :
    HasDerivAt (excursion ω v) (spin ω t * v).re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_response ω t).mul_const v)

/-- A residual in the drift equation costs at most its accumulated budget. -/
lemma excursion_error {ω t : ℝ} {v : ℂ} {r e A B : ℝ → ℝ} (ht : 0 ≤ t)
    (hr : ∀ s, HasDerivAt r ((spin ω s * v).re + e s) s)
    (ha : ∀ s, HasDerivAt A (B s) s) (hb : ∀ s ∈ Ico 0 t, |e s| ≤ B s) :
    |r t - r 0 - excursion ω v t| ≤ A t - A 0 := by
  have hd (s : ℝ) : HasDerivAt (fun u => r u - excursion ω v u) (e s) s := by
    refine ((hr s).sub (hasDerivAt_excursion ω v s)).congr_deriv ?_
    ring
  have he := accumulated ht hd ha (by simpa only [Real.norm_eq_abs] using hb)
  rw [Real.norm_eq_abs, excursion_zero, sub_zero] at he
  rwa [sub_right_comm]

/-!

## B. Sharp all-phase envelope

-/

/-- Peak displacement of a harmonic of amplitude `D` during the first `T` circuits. -/
def helicalPeak (ω D T : ℝ) : ℝ := (if ω = 0 then T else reach ω T 1) * D

lemma excursion_le_peak (ω : ℝ) {t T : ℝ} (ht : t ∈ Icc 0 T) (v : ℂ) :
    excursion ω v t ≤ helicalPeak ω ‖v‖ T := by
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, helicalPeak]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  by_cases h : ω = 0
  · simpa [response, h, abs_of_nonneg ht.1] using ht.2
  · simpa [response, h] using displacement_le_reach ω ht (1, 0)

/-- Choose an entry phase that attains the outward envelope at a specified time. -/
lemma align_response (ω t : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    ∃ v : ℂ, ‖v‖ = D ∧ excursion ω v t = ‖response ω t‖ * D := by
  let u := Complex.exp ((↑(response ω t).arg : ℂ) * Complex.I)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hn : u ≠ 0 := Complex.exp_ne_zero _
  have hp : (‖response ω t‖ : ℂ) * u = response ω t :=
    Complex.norm_mul_exp_arg_mul_I _
  refine ⟨(D : ℂ) / u, ?_, ?_⟩
  · rw [norm_div, hu, div_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hD]
  · have ha : response ω t * (D / u) = (‖response ω t‖ : ℂ) * D := by
      conv_lhs =>
        lhs
        rw [← hp]
      rw [mul_assoc, mul_div_cancel₀ _ hn]
    rw [excursion, ha, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The maximal chord can always be oriented in the positive radial direction. -/
lemma attains_peak (ω : ℝ) {D T : ℝ} (hD : 0 ≤ D) (hT : 0 ≤ T) :
    ∃ v : ℂ, ‖v‖ = D ∧ ∃ t ∈ Icc 0 T, excursion ω v t = helicalPeak ω D T := by
  have hm : ∃ t ∈ Icc 0 T, ‖response ω t‖ = if ω = 0 then T else reach ω T 1 := by
    by_cases h : ω = 0
    · exact ⟨T, right_mem_Icc.mpr hT, by simp [response, h, abs_of_nonneg hT]⟩
    · simpa [response, h] using max_displacement h hT (1, 0)
  obtain ⟨t, ht, he⟩ := hm
  obtain ⟨v, hv, ha⟩ := align_response ω t hD
  exact ⟨v, hv, t, ht, by rw [ha, he, helicalPeak]⟩

/-- Every phase and every classical trajectory avoid the outer wall at clearance `L`. -/
def Confined (ω D L T : ℝ) : Prop :=
  ∀ v : ℂ, ‖v‖ = D → ∀ r : ℝ → ℝ, (∀ s, HasDerivAt r (spin ω s * v).re s) →
    ∀ t ∈ Icc 0 T, r t - r 0 < L

/-- Exact finite-window survival criterion with wall contact counted as loss. -/
lemma confined_iff (ω L : ℝ) {D T : ℝ} (hD : 0 ≤ D) (hT : 0 ≤ T) :
    Confined ω D L T ↔ helicalPeak ω D T < L := by
  constructor
  · intro h
    obtain ⟨v, hv, t, ht, he⟩ := attains_peak ω hD hT
    simpa only [excursion_zero, sub_zero, he] using
      h v hv (excursion ω v) (hasDerivAt_excursion ω v) t ht
  · intro h v hv r hr t ht
    have he := excursion_error (ω := ω) (v := v) (r := r) (e := fun _ => 0)
      (A := fun _ => 0) (B := fun _ => 0) ht.1 (by simpa using hr)
      (fun s => hasDerivAt_const s 0) (by simp)
    have hz : r t - r 0 = excursion ω v t := by
      simpa only [sub_zero, abs_nonpos_iff, sub_eq_zero] using he
    rw [hz]
    exact lt_of_le_of_lt (excursion_le_peak ω ht v) (by rwa [hv])

end Plasma.Stellarator
