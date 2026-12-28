/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.TwoStream
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A planar virtual cathode with a faster population
The two sides of an interior speed zero carry different slow charge densities.

## i. Overview

The outgoing slow current splits into a transmitted part k² and a reflected
part. The left gross slow current is q² k² with q ≥ 1. A faster beam carries
r k² through both sides. Its direction does not affect the field equations.
Coordinates point away from the join, so matching the physical field reverses
the sign of one trace. No pointwise density is assigned at zero speed.

## ii. Key results

* `Joined.traces` forces both field traces to vanish.
* `Joined.location` determines the position of the virtual cathode.
* `capacity` realizes the maximum transmitted slow current for any positive gap.

## iii. Table of contents

- A. Flux matching
- B. Field matching
- C. Current and position

## iv. References

The branch equations and their hypotheses are given in TwoStream.
-/

@[expose] public section
noncomputable section
namespace TwoStream.VirtualCathode
open Set

/-! ## A. Flux matching -/

/-- The shape fixes the endpoint speeds, excess fast energy and current ratios. -/
structure Shape where
  /-- Squared speed of the fast stream at the join. -/
  c : ℝ
  /-- Fast current magnitude relative to transmitted slow current. -/
  r : ℝ
  /-- Amplitude ratio of gross left slow current to transmitted slow current. -/
  q : ℝ
  /-- Square root of the slow speed at the left boundary. -/
  l : ℝ
  /-- Square root of the slow speed at the right boundary. -/
  u : ℝ
  hc : 0 < c
  hr : 0 ≤ r
  hq : 1 ≤ q
  hl : 0 < l
  hu : 0 < u

namespace Shape
variable (s : Shape)

/-- The incident side counts both crossings of every reflected slow particle. -/
def left : Profile := ⟨0, s.c, s.r / s.q^2, le_rfl, s.hc,
  div_nonneg s.hr (sq_nonneg _)⟩

/-- The transmitted side counts one crossing. -/
def right : Profile := ⟨0, s.c, s.r, le_rfl, s.hc, s.hr⟩

/-- Current of the reflected slow population. -/
def back (k : ℝ) := (s.q^2 - 1) * k^2 / 2

/-- The two descriptions give identical fast current and the correct slow split. -/
lemma currents (k : ℝ) :
    0 ≤ s.back k ∧ (s.q*k)^2 = (k^2 + s.back k) + s.back k ∧
    s.left.r * (s.q*k)^2 = s.right.r * k^2 := by
  have hq := s.hq
  have h : 0 < s.q := by linarith
  refine ⟨div_nonneg (mul_nonneg (by nlinarith) (sq_nonneg _)) two_pos.le, ?_, ?_⟩
  · unfold back
    ring
  · change s.r / s.q^2 * (s.q*k)^2 = s.r*k^2
    field_simp

/-- Total gap at unit transmitted slow current. -/
def span := s.left.length s.l / s.q + s.right.length s.u

lemma span_pos : 0 < s.span :=
  add_pos (div_pos (s.left.length_pos s.hl) (lt_of_lt_of_le one_pos s.hq))
    (s.right.length_pos s.hu)

end Shape

/-! ## B. Field matching -/

variable {s : Shape} {k d : ℝ} {x a y b : ℝ → ℝ}

/-- Two branches matched without a sheet charge at their common speed zero. -/
structure Joined (s : Shape) (k d : ℝ) (x a y b : ℝ → ℝ) : Prop where
  left : Branch s.left (s.q*k) s.l x a
  right : Branch s.right k s.u y b
  matchField : a 0 + b 0 = 0
  gap : x s.l + y s.u = d

lemma inner_nonneg {p : Profile} {T : ℝ} (h : Branch p k T x a) : 0 ≤ a 0 := by
  have c : ContinuousOn a (closure (Ioo 0 T)) := by
    rw [closure_Ioo h.span.ne]
    exact h.ca
  have m : (0:ℝ) ∈ closure (Ioo 0 T) := by
    rw [closure_Ioo h.span.ne]
    exact ⟨le_rfl, h.span.le⟩
  have sub : a '' Ioo 0 T ⊆ Ici 0 := by
    rintro _ ⟨u, hu, rfl⟩
    exact (h.sign u hu).le
  exact closure_minimal sub isClosed_Ici (c.image_closure ⟨0, m, rfl⟩)

lemma Joined.traces (h : Joined s k d x a y b) : a 0 = 0 ∧ b 0 = 0 := by
  have l := inner_nonneg h.left
  have r := inner_nonneg h.right
  constructor <;> linarith [h.matchField]

/-! ## C. Current and position -/

/-- Both side lengths are positive and each is determined by the same amplitude. -/
lemma Joined.location (h : Joined s k d x a y b) :
    k*x s.l = s.left.length s.l / s.q ∧ k*y s.u = s.right.length s.u ∧
      0 < x s.l ∧ x s.l < d := by
  have l := h.left.bound.2.mpr h.traces.1
  have r := h.right.bound.2.mpr h.traces.2
  have hq := lt_of_lt_of_le one_pos s.hq
  have hx : 0 < x s.l := pos_of_mul_pos_right (l.symm ▸ s.left.length_pos s.hl :
    0 < s.q*k*x s.l) h.left.amplitude.le
  have hy : 0 < y s.u := pos_of_mul_pos_right (r.symm ▸ s.right.length_pos s.hu :
    0 < k*y s.u) h.right.amplitude.le
  exact ⟨(eq_div_iff hq.ne').mpr (by linarith), r, hx, by linarith [h.gap]⟩

lemma Joined.exact (h : Joined s k d x a y b) : k*d = s.span := by
  rw [← h.gap, mul_add, h.location.1, h.location.2.1, Shape.span]

/-- Existence and uniqueness of the transmitted amplitude at fixed geometry. -/
lemma feasible (s : Shape) (hd : 0 < d) :
    (∃ x a y b, Joined s k d x a y b) ↔ k = s.span / d := by
  constructor
  · rintro ⟨x,a,y,b,h⟩
    exact (eq_div_iff hd.ne').mpr h.exact
  · intro e
    have hk : 0 < k := e.symm ▸ div_pos s.span_pos hd
    have hq := lt_of_lt_of_le one_pos s.hq
    refine ⟨_, _, _, _, attain s.left (mul_pos hq hk) s.hl,
      attain s.right hk s.hu, by simp [Profile.critical], ?_⟩
    have z := (eq_div_iff hd.ne').mp e
    unfold Shape.span at z
    field_simp at z ⊢
    linarith

/-- Sharp slow transmitted current. The faster through-current is fixed in ratio. -/
lemma capacity (s : Shape) (hd : 0 < d) :
    IsGreatest {j : ℝ | ∃ k x a y b, Joined s k d x a y b ∧ j = k^2}
      ((s.span / d)^2) := by
  obtain ⟨x,a,y,b,h⟩ := (feasible (k := s.span / d) s hd).mpr rfl
  refine ⟨⟨_, x, a, y, b, h, rfl⟩, ?_⟩
  rintro _ ⟨z, X, A, Y, B, H, rfl⟩
  exact le_of_eq (congrArg (fun v : ℝ => v^2) ((eq_div_iff hd.ne').mpr H.exact))

end TwoStream.VirtualCathode
