/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.CathodeStability
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Dynamics of a regular electric field zero
A moving zero satisfies an exact acceleration law determined by local moment gradients.

## i. Overview

The input is the characteristic form of Gauss, continuity and momentum balance
along arbitrary differentiable paths. The current I includes displacement current.
The second velocity moment P includes bulk momentum flux. No damping law is
assumed. Finite positive density at the zero excludes singular cold cusps.

## ii. Key results

* `Track.acceleration` derives the second derivative of the zero.
* `Track.stability` tests the reduced model using a residual in local gradients.

## iii. Table of contents

- A. Moment equations
- B. Acceleration
- C. Stability certificate

## iv. References

The comparison estimate is from CathodeStability.
-/

@[expose] public section
noncomputable section
namespace TwoStream.FieldZero
open Set VirtualCathode VirtualCathode.Stability

/-! ## A. Moment equations -/

/-- Planar fields with the carrier charge and mass normalized to one. -/
structure Fields where
  /-- Electric field. -/
  E : ℝ → ℝ → ℝ
  /-- Charge density. -/
  ρ : ℝ → ℝ → ℝ
  /-- Conduction current. -/
  J : ℝ → ℝ → ℝ
  /-- Momentum flux. -/
  P : ℝ → ℝ → ℝ
  /-- Spatially constant total current. -/
  I : ℝ → ℝ

/-- Eulerian moment equations expressed by their chain rules along every
differentiable observer. Constant observers recover the time derivatives. -/
structure Laws (m : Fields) : Prop where
  drive : Differentiable ℝ m.I
  gauss : ∀ t x, HasDerivAt (m.E t) (m.ρ t x) x
  field : ∀ (q : ℝ → ℝ) (v t : ℝ), HasDerivAt q v t →
    HasDerivAt (fun u => m.E u (q u)) (m.I t - m.J t (q t) + v*m.ρ t (q t)) t
  charge : ∀ (q : ℝ → ℝ) (v t : ℝ), HasDerivAt q v t →
    HasDerivAt (fun u => m.ρ u (q u))
      (-deriv (m.J t) (q t) + v*deriv (m.ρ t) (q t)) t
  momentum : ∀ (q : ℝ → ℝ) (v t : ℝ), HasDerivAt q v t →
    HasDerivAt (fun u => m.J u (q u))
      (m.ρ t (q t)*m.E t (q t) - deriv (m.P t) (q t) + v*deriv (m.J t) (q t)) t
  gradients : ∀ t, Differentiable ℝ (m.ρ t) ∧ Differentiable ℝ (m.J t) ∧
    Differentiable ℝ (m.P t)

/-- A differentiable field zero. No second derivative is supplied. -/
structure Track (m : Fields) (q : ℝ → ℝ) : Prop extends Laws m where
  smooth : Differentiable ℝ q
  zero : ∀ t, m.E t (q t) = 0
  positive : ∀ t, 0 < m.ρ t (q t)

variable {m : Fields} {q : ℝ → ℝ}

/-- The velocity of the zero follows from the total current constraint. -/
lemma Track.speed (h : Track m q) (t : ℝ) :
    deriv q t = (m.J t (q t) - m.I t) / m.ρ t (q t) := by
  have hd := h.field q _ t (h.smooth t).hasDerivAt
  rw [show (fun u => m.E u (q u)) = fun _ => 0 from funext h.zero] at hd
  rw [eq_div_iff (h.positive t).ne']
  linarith [hd.unique (hasDerivAt_const t (0:ℝ))]

/-! ## B. Acceleration -/

/-- Rate of total current plus the gradient of momentum flux in a frame
traveling at velocity v. Velocity is fixed in the spatial derivative. -/
def stress (m : Fields) (t x v : ℝ) := deriv m.I t + deriv (m.P t) x -
  2*v*deriv (m.J t) x + v^2*deriv (m.ρ t) x

lemma stress_eq (h : Laws m) (t x v : ℝ) :
    stress m t x v = deriv m.I t +
      deriv (fun y => m.P t y - 2*v*m.J t y + v^2*m.ρ t y) x := by
  obtain ⟨r,j,p⟩ := h.gradients t
  have e := ((p x).hasDerivAt.fun_sub ((j x).hasDerivAt.const_mul (2*v))).fun_add
    ((r x).hasDerivAt.const_mul (v^2))
  rw [e.deriv, stress]
  ring

/-- Local moment gradients determine the acceleration without a closure for P. -/
lemma Track.acceleration (h : Track m q) (t : ℝ) :
    HasDerivAt (deriv q) (-stress m t (q t) (deriv q t) / m.ρ t (q t)) t := by
  have dq := (h.smooth t).hasDerivAt
  have dj := (h.momentum q _ t dq).fun_sub (h.drive t).hasDerivAt
  have dr := h.charge q _ t dq
  have hd := dj.div dr (h.positive t).ne'
  rw [h.zero t] at hd
  have he := (eq_div_iff (h.positive t).ne').mp (h.speed t)
  have hp := h.positive t
  have eq : deriv q = fun u => (m.J u (q u) - m.I u) / m.ρ u (q u) := funext h.speed
  conv => arg 1; rw [eq]
  convert hd using 1
  unfold stress
  rw [← he]
  field_simp
  ring

/-! ## C. Stability certificate -/

/-- The force missing from the damped capacity law, evaluated at the zero. -/
def residual (m : Fields) (p : ℝ) (q : ℝ → ℝ) (t : ℝ) :=
  deriv q t + imbalance p (q t) - stress m t (q t) (deriv q t) / m.ρ t (q t)

lemma Track.motion (h : Track m q) (p T : ℝ)
    (inside : ∀ t ∈ Icc 0 T, q t ∈ Ioo (0:ℝ) 1) :
    Motion p T q (deriv q) (residual m p q) := by
  refine ⟨inside, fun t _ => (h.smooth t).hasDerivAt, ?_⟩
  intro t _
  convert h.acceleration t using 1
  unfold residual
  ring

/-- A checkable inequality on stress, with no acceleration in the hypothesis. -/
lemma Track.stability (h : Track m q) {T ε p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (ht : 0 < T)
    (inside : ∀ t ∈ Icc 0 T, q t ∈ Ioo (0:ℝ) 1)
    (bound : ∀ t ∈ Icc 0 T,
      |m.ρ t (q t)*(deriv q t + imbalance p (q t)) - stress m t (q t) (deriv q t)| ≤
        ε*m.ρ t (q t)) :
    4*(q T-p)^2 + (deriv q T)^2/4 ≤ 15/4*ε^2 +
      (energy p (q 0) (deriv q 0) - 15/4*ε^2) * Real.exp (-(T/3)) := by
  apply (lower _ _ (inside T ⟨ht.le,le_rfl⟩)).trans
  apply (h.motion p T inside).robust hp ht
  intro t hm
  have r := h.positive t
  unfold residual
  rw [sub_div' r.ne', abs_div, abs_of_pos r, div_le_iff₀ r, mul_comm _ (m.ρ t (q t))]
  exact bound t hm

end TwoStream.FieldZero
