/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.ClassicalMechanics.StuartLandau.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Critical phase drift and sign control

## i. Overview

The critical solution gives an exact logarithmic phase delay or advance.
A family of explicit times certifies its unbounded magnitude when the
amplitude-dependent angular velocity is nonzero.

## ii. Key results

- `critical_phase_at_exp_time`: exact phase shift at an explicit time.
- `critical_phase_unbounded`: unbounded magnitude of the nonlinear phase displacement.
- `opposite_sign_control`: sign-sensitive derivative regression example.

## iii. Table of contents

- A. Exact critical phase displacement

## iv. References

- See `StuartLandau.Basic` for the normal-form convention.
-/

@[expose] public section

namespace StuartLandau

/-!
## A. Exact critical phase displacement
-/

/-- At an explicitly specified time the nonlinear phase shift is exactly
`γ * z / (2*β)`, for any nonnegative real `z`. -/
lemma critical_phase_at_exp_time {β γ ω θ₀ r₀ z : ℝ}
    (hβ : 0 < β) (hr₀ : 0 < r₀) (hz : 0 ≤ z) :
    let t := (Real.exp z - 1) / (2 * β * r₀ ^ 2)
    0 ≤ t ∧ criticalPhase β γ ω θ₀ t r₀ - (θ₀ + ω * t) =
      γ * z / (2 * β) := by
  dsimp only
  have hp : 0 < 2 * β * r₀ ^ 2 := by positivity
  have he : 1 ≤ Real.exp z := Real.one_le_exp_iff.mpr hz
  refine ⟨div_nonneg (sub_nonneg.mpr he) hp.le, ?_⟩
  have hd : criticalDenom β r₀ ((Real.exp z - 1) / (2 * β * r₀ ^ 2)) =
      Real.exp z := by
    unfold criticalDenom
    field_simp [hp.ne']
    ring
  simp only [criticalPhase, hd, Real.log_exp]
  ring

/-- A nonzero amplitude-phase coupling yields arbitrarily large absolute
phase displacement from the linear reference, despite the radius decaying. -/
lemma critical_phase_unbounded {β γ ω θ₀ r₀ : ℝ}
    (hβ : 0 < β) (hr₀ : 0 < r₀) (hγ : γ ≠ 0) (C : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ C <
      |criticalPhase β γ ω θ₀ t r₀ - (θ₀ + ω * t)| := by
  let z := (2 * β) * (max C 0 + 1) / |γ|
  have hz : 0 ≤ z := by
    unfold z
    positivity
  obtain ⟨ht, he⟩ := critical_phase_at_exp_time
    (γ := γ) (ω := ω) (θ₀ := θ₀) hβ hr₀ hz
  refine ⟨(Real.exp z - 1) / (2 * β * r₀ ^ 2), ht, ?_⟩
  rw [he, abs_div, abs_mul, abs_of_nonneg hz, abs_of_pos (by positivity : 0 < 2 * β)]
  have hγ' : 0 < |γ| := abs_pos.mpr hγ
  have heq : |γ| * z / (2 * β) = max C 0 + 1 := by
    dsimp [z]
    field_simp [hβ.ne',hγ'.ne']
  rw [heq]
  linarith [le_max_left C 0]

/-- The sign is not arbitrary: for the convention in Basic, subtracting the
logarithm at radius 1/2 would give the wrong instantaneous frequency. -/
lemma opposite_sign_control {r θ : ℝ → ℝ} {t : ℝ}
    (hr : r t = 1 / 2) (h : IsPolarSolutionAt 1 1 0 1 r θ t) :
    HasDerivAt (fun s => θ s - Real.log (r s)) (-1 / 2) t := by
  obtain ⟨hp, hrad, hθ⟩ := h
  convert hθ.sub (hrad.log hp.ne') using 1
  rw [hr]
  norm_num

end StuartLandau
