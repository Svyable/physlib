/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.BoundaryReflection
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Reflection ambiguity without endpoint fields
The monoenergetic limit admits distinct splits at identical gap, speeds and injection.

## i. Overview

Set the fast population to zero and allow the reflection fraction to vary.
The exact current relation yields a square deficit and a sharp lower envelope.
An explicit pair of joined solutions exhibits the ambiguity left by removing
field measurements from the inverse problem.

## ii. Key results

* `envelope` characterizes the sole possible equality ratio.
* `ambiguous` realizes return fractions zero and 24/25 at identical injection.
* `positionStability` bounds steady displacement by relative injection excess.

## iii. Table of contents

- A. Monoenergetic capacity
- B. A pair of joined solutions
- C. Steady position sensitivity

## iv. References

The branch matching and current normalization follow VirtualCathode.
-/

@[expose] public section
noncomputable section
namespace TwoStream.VirtualCathode.Mono
open Set Real

/-! ## A. Monoenergetic capacity -/

variable {s : Shape} {k d : ℝ} {x a y b : ℝ → ℝ}

lemma length {p : Profile} (hm : p.m = 0) (hr : p.r = 0) {T : ℝ} (ht : 0 < T) :
    p.length T = √2 * T^3 / 3 := by
  let g := fun t : ℝ => p.length t - √2*t^3/3
  have he : (√2)^2 = 2 := sq_sqrt (by norm_num)
  have hn : 0 < √2 := by positivity
  have hw (t : ℝ) : p.weight t = √2*t^2 := by
    simp only [Profile.weight, Profile.scale, Profile.slow, hm, hr, zero_add,
      zero_mul, add_zero, mul_one]
    rw [div_eq_iff hn.ne']
    linear_combination -t^2*he
  have dg (t : ℝ) : HasDerivAt g 0 t := by
    have h := (p.dLength t).fun_sub ((((hasDerivAt_id' t).pow 3).const_mul (√2)).div_const 3)
    rw [hw] at h
    convert h using 1
    norm_num
    ring
  obtain ⟨_,_,e⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) ht
    (fun t _ => (dg t).continuousAt.continuousWithinAt) (fun t _ => dg t)
  have z := (eq_div_iff (sub_ne_zero.mpr ht.ne')).mp e
  have h0 : g 0 = 0 := by simp [g, Profile.length]
  rw [zero_mul, h0, sub_zero] at z
  exact sub_eq_zero.mp z.symm

lemma span (hr : s.r = 0) :
    s.span = √2 / 3 * (s.l^3 / s.q + s.u^3) := by
  rw [Shape.span, length (p := s.left) rfl (by simp [Shape.left, hr]) s.hl,
    length (p := s.right) rfl hr s.hu]
  ring

/-- Eliminate the unknown transmitted amplitude from the incident current law. -/
lemma injection (hr : s.r = 0) (h : Joined s k d x a y b) :
    9*s.incident k*d^2 = (s.q^2+1)*(s.l^3 / s.q + s.u^3)^2 := by
  have e := congrArg (fun v : ℝ => v^2) (h.exact.trans (span hr))
  simp only [mul_pow, div_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at e
  unfold Shape.incident Shape.back
  linear_combination 9/2*(s.q^2+1)*e

/-- A sharp lower bound on incident current when the equality ratio is admissible. -/
lemma envelope (hr : s.r = 0) (h : Joined s k d x a y b) :
    (s.l^2+s.u^2)^3 ≤ 9*s.incident k*d^2 ∧
    (9*s.incident k*d^2 = (s.l^2+s.u^2)^3 ↔ s.l = s.q*s.u) := by
  have hq := one_pos.trans_le s.hq
  have hl := s.hl
  have hu := s.hu
  let C := (s.q^2*s.u^4 + 2*s.q*s.l^3*s.u + 2*s.q*s.l*s.u^3 + s.l^4)/s.q^2
  have hc : 0 < C := by unfold C; positivity
  have e : 9*s.incident k*d^2 - (s.l^2+s.u^2)^3 = (s.l-s.q*s.u)^2*C := by
    rw [injection hr h]
    unfold C
    field_simp
    ring
  constructor
  · exact sub_nonneg.mp (e.symm ▸ mul_nonneg (sq_nonneg _) hc.le)
  · rw [← sub_eq_zero, e, mul_eq_zero, or_iff_left hc.ne', sq_eq_zero_iff, sub_eq_zero]

/-- Every pair with entrance speed at least the exit speed has an attaining
shape at every positive gap. -/
lemma sharp {l u : ℝ} (hu : 0 < u) (hl : u ≤ l) (hd : 0 < d) :
    ∃ (w : Shape) (j : ℝ) (X A Y B : ℝ → ℝ),
      Joined w j d X A Y B ∧ w.l = l ∧ w.u = u ∧ w.r = 0 ∧
      9*w.incident j*d^2 = (l^2+u^2)^3 := by
  let w : Shape := ⟨1,0,l/u,l,u,one_pos,le_rfl,
    (le_div_iff₀ hu).mpr (by simpa using hl),hu.trans_le hl,hu⟩
  obtain ⟨X,A,Y,B,H⟩ := (feasible (k := w.span / d) w hd).mpr rfl
  exact ⟨w,_,X,A,Y,B,H,rfl,rfl,rfl,(envelope rfl H).2.mpr (div_mul_cancel₀ l hu.ne').symm⟩

/-! ## B. A pair of joined solutions -/

/-- Boundary observations excluding the endpoint fields. -/
def realizes (l u d I fraction : ℝ) : Prop :=
  ∃ (s : Shape) (k : ℝ) (x a y b : ℝ → ℝ), Joined s k d x a y b ∧
    s.l = l ∧ s.u = u ∧ s.r = 0 ∧ s.incident k = I ∧ s.back k / I = fraction

/-- Even the gap and both endpoint speeds together with the incident current
cannot distinguish complete transmission from 96 percent reflection. -/
lemma ambiguous :
    ∃ l : ℝ, 0 < l ∧ l^3 = 14 ∧ realizes l 1 (5*√2) 1 0 ∧
      realizes l 1 (5*√2) 1 (24/25) := by
  obtain ⟨l,hl,he⟩ := intermediate_value_Icc (f := fun t : ℝ => t^3)
    (by norm_num : (2:ℝ) ≤ 3) (continuous_id.pow 3).continuousOn
    (show (14:ℝ) ∈ Icc ((2:ℝ)^3) ((3:ℝ)^3) by constructor <;> norm_num)
  change l^3 = 14 at he
  have hp : 0 < l := by linarith [hl.1]
  have hd : 0 < 5*√2 := by positivity
  let w : Shape := ⟨1,0,1,l,1,one_pos,le_rfl,le_rfl,hp,one_pos⟩
  let z : Shape := ⟨1,0,7,l,1,one_pos,le_rfl,by norm_num,hp,one_pos⟩
  have hw : (1:ℝ) = w.span / (5*√2) := by
    rw [eq_div_iff hd.ne', span (s := w) rfl]
    dsimp only [w]
    rw [he]
    ring
  have hz : (1:ℝ)/5 = z.span / (5*√2) := by
    rw [eq_div_iff hd.ne', span (s := z) rfl]
    dsimp only [z]
    rw [he]
    ring
  obtain ⟨X,A,Y,B,H⟩ := (feasible w hd).mpr hw
  obtain ⟨U,C,V,D,G⟩ := (feasible z hd).mpr hz
  refine ⟨l,hp,he,⟨w,1,X,A,Y,B,H,rfl,rfl,rfl,?_,?_⟩,
    ⟨z,1/5,U,C,V,D,G,rfl,rfl,rfl,?_,?_⟩⟩ <;>
    norm_num [Shape.incident, Shape.back, w, z]


/-! ## C. Steady position sensitivity -/

/-- Dimensionless injection relative to the unconstrained minimum. -/
def load (s : Shape) (k d : ℝ) :=
  9*s.incident k*d^2/(s.l^2+s.u^2)^3

/-- Fraction of the gap occupied by the left branch at the minimum. -/
def center (s : Shape) := s.l^2/(s.l^2+s.u^2)

/-- Express injection directly in terms of the observed join location. -/
lemma positionLaw (hr : s.r = 0) (h : Joined s k d x a y b) :
    let z := x s.l/d
    load s k d = (center s)^3/z^2 + (1-center s)^3/(1-z)^2 := by
  have hx := h.location.2.2.1
  have hy := h.location.2.2.2
  have hd := hx.trans hy
  have ht := sub_pos.mpr hy
  have hl := s.hl
  have hu := s.hu
  have hq := one_pos.trans_le s.hq
  have el := (eq_div_iff hq.ne').mp h.location.1
  have er := h.location.2.1
  rw [length (p := s.left) rfl (by simp [Shape.left, hr]) s.hl] at el
  rw [length (p := s.right) rfl hr s.hu] at er
  rw [show y s.u = d-x s.l by linarith [h.gap]] at er
  have L := congrArg (fun z : ℝ => z^2) el
  have R := congrArg (fun z : ℝ => z^2) er
  simp only [div_pow, mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at L R
  have ll : s.l^6 / (x s.l)^2 = 9/2 * (s.q*k)^2 := by
    rw [div_eq_iff (sq_pos_of_pos hx).ne']
    linarith
  have rr : s.u^6 / (d-x s.l)^2 = 9/2 * k^2 := by
    rw [div_eq_iff (sq_pos_of_pos ht).ne']
    linarith
  dsimp only [load, center]
  rw [show 1-x s.l/d = (d-x s.l)/d by field_simp]
  rw [show 1-s.l^2/(s.l^2+s.u^2) = s.u^2/(s.l^2+s.u^2) by field_simp; ring]
  calc
    _ = (s.l^6/(x s.l)^2 + s.u^6/(d-x s.l)^2)*d^2/(s.l^2+s.u^2)^3 := by
      rw [ll, rr]
      unfold Shape.incident Shape.back
      ring
    _ = _ := by field_simp

/-- The relative injection excess is exactly quadratic in displacement
times a positive factor depending on the two positions. -/
lemma response {p z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    p^3/z^2 + (1-p)^3/(1-z)^2 - 1 =
      (z-p)^2 * (2/(z*(1-z)) + p/z^2 + (1-p)/(1-z)^2) := by
  have h1 := sub_pos.mpr hz.2
  have h0 := hz.1
  field_simp
  ring

/-- A steady displacement estimate without a time evolution hypothesis. -/
lemma positionStability (hr : s.r = 0) (h : Joined s k d x a y b) :
    8*(x s.l/d-center s)^2 ≤ load s k d - 1 := by
  have hx := h.location.2.2.1
  have hy := h.location.2.2.2
  have hd := hx.trans hy
  have hz : x s.l/d ∈ Ioo (0:ℝ) 1 := ⟨div_pos hx hd, (div_lt_one hd).mpr hy⟩
  have hl := s.hl
  have hu := s.hu
  have c0 : 0 < center s := by unfold center; positivity
  have c1 : 0 < 1-center s := by
    apply sub_pos.mpr
    exact (div_lt_one (by positivity : 0 < s.l^2+s.u^2)).mpr
      (lt_add_of_pos_right _ (sq_pos_of_pos hu))
  rw [positionLaw hr h, response hz, mul_comm 8]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have e : 8 ≤ 2/(x s.l/d*(1-x s.l/d)) := by
    rw [le_div_iff₀ (mul_pos hz.1 (sub_pos.mpr hz.2))]
    nlinarith [sq_nonneg (2*(x s.l/d)-1)]
  exact (e.trans (le_add_of_nonneg_right (div_nonneg c0.le (sq_nonneg _)))).trans
    (le_add_of_nonneg_right (div_nonneg c1.le (sq_nonneg _)))

end TwoStream.VirtualCathode.Mono
