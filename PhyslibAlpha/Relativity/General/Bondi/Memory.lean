/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Nonlinear gravitational memory from the Bondi constraint

Integrate the vacuum mass-aspect equation at a fixed angle on null infinity.

## i. Overview

Use geometric units and write the news in an orthonormal angular frame with
entries (p,q) and (q,-p). Its squared norm is twice the sum of their squares.
The mass aspect is m and the double angular divergence of the shear is d.
The local vacuum constraint is taken as input. The memory source d(b) - d(a)
then separates into a mass-aspect change and a nonnegative radiation term.
This is a statement about asymptotic data, with no bulk existence assumption.

## ii. Key results

- `memory_balance` separates the endpoint and news contributions.
- `radiation_zero_iff` characterizes zero integrated flux on a nonempty window.
- `memory_lower_bound` relates one polarization's net shear change to the flux.

## iii. Table of contents

- A. Vacuum balance
- B. Rigidity and shear change

## iv. References

* Éanna É. Flanagan and D. A. Nichols, Conserved charges of the extended
  Bondi-Metzner-Sachs algebra, equations (2.4) and (2.11a), arXiv:1510.03386.
-/

@[expose] public section

namespace GeneralRelativity.Bondi

open Set

/-!
## A. Vacuum balance
-/

/-- The radiation term in four times the vacuum mass-aspect equation. -/
noncomputable def radiation (p q : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ u in a..b, (p u ^ 2 + q u ^ 2)

/-- At a fixed angle, r is the double angular divergence of the news.
Time differentiation commutes with the angular divergence of the shear. -/
structure VacuumBalance (m d r p q : ℝ → ℝ) : Prop where
  /-- First polarization of the news. -/
  plus : Continuous p
  /-- Second polarization of the news. -/
  cross : Continuous q
  /-- Evolution of the double divergence of the shear. -/
  shear : ∀ u, HasDerivAt d (r u) u
  /-- Vacuum Bondi constraint with the nonlinear news term retained. -/
  mass : ∀ u, HasDerivAt m ((r u - (p u ^ 2 + q u ^ 2)) / 4) u

variable {m d r p q : ℝ → ℝ} {a b : ℝ}

/-- The angular memory source includes both the mass change and the squared news. -/
lemma memory_balance (h : VacuumBalance m d r p q) (a b : ℝ) :
    d b - d a = 4 * (m b - m a) + radiation p q a b := by
  have hd (u : ℝ) : HasDerivAt (fun v => d v - 4 * m v) (p u ^ 2 + q u ^ 2) u := by
    convert (h.shear u).sub ((h.mass u).const_mul 4) using 1
    ring
  have hc : Continuous (fun u => p u ^ 2 + q u ^ 2) := (h.plus.pow 2).add (h.cross.pow 2)
  unfold radiation
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable _ _)]
  ring

/-!
## B. Rigidity and shear change
-/

/-- Cancellation between different times or polarizations cannot erase radiated flux. -/
lemma radiation_zero_iff (hp : Continuous p) (hq : Continuous q) (hab : a < b) :
    radiation p q a b = 0 ↔ ∀ u ∈ Icc a b, p u = 0 ∧ q u = 0 := by
  have hc : Continuous (fun u => p u ^ 2 + q u ^ 2) := (hp.pow 2).add (hq.pow 2)
  constructor
  · intro hz u hu
    by_contra hn
    have hpos : 0 < p u ^ 2 + q u ^ 2 := by
      by_contra! h
      exact hn ⟨by nlinarith [sq_nonneg (q u)], by nlinarith [sq_nonneg (p u)]⟩
    exact (ne_of_gt (intervalIntegral.integral_pos hab hc.continuousOn
      (fun _ _ => by positivity) ⟨u, hu, hpos⟩)) hz
  · intro h
    unfold radiation
    calc
      _ = ∫ _ in a..b, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hab.le]
        intro u hu
        simp [(h u hu).1, (h u hu).2]
      _ = 0 := by simp

/-- The sharp constant-news lower bound for a prescribed shear change. -/
lemma memory_lower_bound (hp : Continuous p) (hq : Continuous q) (hab : a < b)
    {c : ℝ → ℝ} (hc : ∀ t, HasDerivAt c (p t) t) :
    (c b - c a) ^ 2 ≤ (b - a) * radiation p q a b := by
  let s := (c b - c a) / (b - a)
  have hs : s * (b - a) = c b - c a := div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')
  have hf : Continuous (fun t => p t ^ 2 + q t ^ 2) := (hp.pow 2).add (hq.pow 2)
  have hw : Continuous (fun t => 2 * s * p t) := continuous_const.mul hp
  have hi : (∫ t in a..b, (2 * s * p t - s ^ 2)) ≤ radiation p q a b := by
    have hl : Continuous (fun t => 2 * s * p t - s ^ 2) :=
      (continuous_const.mul hp).sub continuous_const
    apply intervalIntegral.integral_mono_on hab.le (hl.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)
    intro t _
    nlinarith [sq_nonneg (p t - s), sq_nonneg (q t)]
  rw [intervalIntegral.integral_sub (hw.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable a b :
      IntervalIntegrable (fun _ => s ^ 2) MeasureTheory.volume a b),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hc t) (hp.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul] at hi
  calc
    _ = (b - a) * (2 * s * (c b - c a) - (b - a) * s ^ 2) := by rw [← hs]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hab.le)

end GeneralRelativity.Bondi
