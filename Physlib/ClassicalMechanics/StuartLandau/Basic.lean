/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.SpaceAndTime.Time.Derivatives
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Stuart–Landau oscillator in polar coordinates

## i. Overview

For positive radius, consider the deterministic normal form
`r' = μ*r - β*r^3`, `θ' = ω + γ*r^2` with `β > 0`.
The logarithmic phase coordinate decouples exactly, including at the critical
value `μ = 0`. Angles here are real lifts, not classes modulo `2π`.

## ii. Key results

- `hasDerivAt_isochronPhase`: exact constant phase speed.
- `hasDerivAt_invRadiusSq`: the reciprocal squared radius satisfies a linear equation.
- `critical_solution`: explicit positive-radius solution at the critical parameter.

## iii. Table of contents

- A. Normal form and phase coordinates
- B. Critical solution

## iv. References

- Rosenblum and Pikovsky, *Nonlinear phase coupling functions: a numerical study*
  (2019), opposite sign convention for the cubic imaginary term.
  [ref: rosenblum2019nonlinear]
-/

@[expose] public section

namespace StuartLandau

/-!
## A. Normal form and phase coordinates
-/

/-- The normal-form polar evolution at one instant of a real time parametrization. -/
def IsPolarSolutionAt (μ β ω γ : ℝ) (r θ : ℝ → ℝ) (t : ℝ) : Prop :=
  0 < r t ∧ HasDerivAt r (μ * r t - β * r t ^ 3) t ∧
    HasDerivAt θ (ω + γ * r t ^ 2) t

/-- The phase that has constant speed, on the positive-radius domain. -/
noncomputable def isochronPhase (β γ : ℝ) (r θ : ℝ → ℝ) (t : ℝ) : ℝ :=
  θ t + (γ / β) * Real.log (r t)

/-- Exact phase decoupling for arbitrary real bifurcation parameter. -/
lemma hasDerivAt_isochronPhase {μ β ω γ t : ℝ} {r θ : ℝ → ℝ}
    (hβ : 0 < β) (h : IsPolarSolutionAt μ β ω γ r θ t) :
    HasDerivAt (isochronPhase β γ r θ) (ω + γ * μ / β) t := by
  obtain ⟨hr, hrad, hθ⟩ := h
  have hh := hθ.add (HasDerivAt.const_mul (γ / β) (hrad.log hr.ne'))
  convert hh using 1
  · rfl
  · field_simp [hβ.ne', hr.ne']
    ring

/-- The corresponding intrinsic Time derivative, using Physlib's existing bridge. -/
lemma timeDeriv_isochronPhase {μ β ω γ : ℝ} {r θ : ℝ → ℝ} (t : Time)
    (hβ : 0 < β) (h : IsPolarSolutionAt μ β ω γ r θ (Time.toRealCLE t)) :
    Time.deriv (fun s => isochronPhase β γ r θ (Time.toRealCLE s)) t =
      ω + γ * μ / β :=
  Time.deriv_comp_toRealCLE_of_hasDerivAt _ _ _ (hasDerivAt_isochronPhase hβ h)

/-- The inverse squared radius obeys a linear equation, with no case split on μ. -/
lemma hasDerivAt_invRadiusSq {μ β ω γ t : ℝ} {r θ : ℝ → ℝ}
    (h : IsPolarSolutionAt μ β ω γ r θ t) :
    HasDerivAt (fun s => (r s)⁻¹ ^ 2) (2 * β - 2 * μ * (r t)⁻¹ ^ 2) t := by
  obtain ⟨hr, hrad, _⟩ := h
  have hh := (hrad.inv hr.ne').pow 2
  convert hh using 1
  simp only [Pi.inv_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  field_simp [hr.ne']
  ring

/-!
## B. Critical solution
-/

/-- The exact dimensionless denominator at the critical parameter μ = 0. -/
def criticalDenom (β r₀ t : ℝ) : ℝ := 1 + 2 * β * r₀ ^ 2 * t

/-- Positive critical radius on nonnegative time. -/
noncomputable def criticalRadius (β r₀ t : ℝ) : ℝ :=
  r₀ * (Real.sqrt (criticalDenom β r₀ t))⁻¹

/-- Critical real phase; the nonlinear shift is logarithmic in the denominator. -/
noncomputable def criticalPhase (β γ ω θ₀ t : ℝ) (r₀ : ℝ) : ℝ :=
  θ₀ + ω * t + (γ / (2 * β)) * Real.log (criticalDenom β r₀ t)

private lemma criticalDenom_pos {β r₀ t : ℝ} (hβ : 0 < β) (ht : 0 ≤ t) :
    0 < criticalDenom β r₀ t := by
  unfold criticalDenom
  positivity

/-- Initial data are the prescribed radius and lifted phase. -/
lemma critical_initial (β γ ω θ₀ r₀ : ℝ) :
    criticalRadius β r₀ 0 = r₀ ∧ criticalPhase β γ ω θ₀ 0 r₀ = θ₀ := by
  simp [criticalRadius, criticalPhase, criticalDenom]

/-- The explicit critical trajectories have the actual polar derivatives, not only
a formal algebraic identity. -/
lemma critical_solution {β γ ω θ₀ r₀ t : ℝ}
    (hβ : 0 < β) (hr₀ : 0 < r₀) (ht : 0 ≤ t) :
    IsPolarSolutionAt 0 β ω γ (criticalRadius β r₀)
      (fun s => criticalPhase β γ ω θ₀ s r₀) t := by
  have hd := criticalDenom_pos (r₀ := r₀) hβ ht
  have hs := Real.sqrt_pos.2 hd
  have hD : HasDerivAt (criticalDenom β r₀) (2 * β * r₀ ^ 2) t := by
    have hmul : HasDerivAt (fun s : ℝ => (2 * β * r₀ ^ 2) * s) (2 * β * r₀ ^ 2) t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (2 * β * r₀ ^ 2)
    exact hmul.const_add 1
  refine ⟨mul_pos hr₀ (inv_pos.2 hs), ?_, ?_⟩
  · convert HasDerivAt.const_mul r₀ ((hD.sqrt hd.ne').inv hs.ne') using 1
    · rfl
    · simp only [criticalRadius, zero_mul, zero_sub]
      field_simp [hs.ne']
  · have hlin : HasDerivAt (fun s : ℝ => θ₀ + ω * s) ω t := by
      have hmul : HasDerivAt (fun s : ℝ => ω * s) ω t := by
        simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul ω
      exact hmul.const_add θ₀
    convert hlin.add (HasDerivAt.const_mul (γ / (2 * β)) (hD.log hd.ne')) using 1
    · rfl
    · simp only [criticalRadius]
      field_simp [hs.ne',hd.ne',hβ.ne']
      rw [Real.sq_sqrt hd.le]
      ring

end StuartLandau
