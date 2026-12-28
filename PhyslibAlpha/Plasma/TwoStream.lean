/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Two cold streams with unequal energy
A speed coordinate removes the endpoint singularity from a planar current bound.

## i. Overview

In normalized units let the slow speed be m + t² and the fast speed have
squared excess c > 0. Here t is a coordinate, not time. Both species have
the same charge to mass ratio. Current magnitudes are k² and r k².
The coordinate runs away from the slowest point on a monotone branch.
The equations hold on the open branch, with continuous endpoint traces.

## ii. Key results

* `Branch.invariant` integrates the coupled equations.
* `Branch.bound` bounds the slow current amplitude times the gap.
* `attain` constructs a zero initial field solution.

## iii. Table of contents

- A. Speeds and field
- B. Branch equations
- C. Sharp distance bound

## iv. References

The derivation below uses the normalized work and planar Gauss equations.
-/

@[expose] public section
noncomputable section
namespace TwoStream
open Set Real

/-! ## A. Speeds and field -/

/-- Minimum slow speed, squared speed difference and fast to slow current ratio. -/
structure Profile where
  /-- Slow speed at the inner endpoint. -/
  m : ℝ
  /-- Fast squared speed minus slow squared speed. -/
  c : ℝ
  /-- Fast current magnitude divided by gross slow current. -/
  r : ℝ
  hm : 0 ≤ m
  hc : 0 < c
  hr : 0 ≤ r

namespace Profile
variable (p : Profile)

/-- Slow speed, possibly zero at the inner endpoint. -/
def slow (t : ℝ) := p.m + t^2

/-- The faster stream has the same kinetic energy increment per unit mass. -/
def fast (t : ℝ) := √(p.slow t ^ 2 + p.c)

/-- The speed increment ratio after rationalizing the square root. -/
def ratio (t : ℝ) := (p.slow t + p.m) / (p.fast t + p.fast 0)

/-- Desingularized field amplitude. -/
def scale (t : ℝ) := √(2 * (1 + p.r * p.ratio t))

/-- Field at unit slow current for a zero initial field. -/
def critical (t : ℝ) := t * p.scale t

/-- Distance per unit coordinate at unit slow current and zero initial field. -/
def weight (t : ℝ) := 2 * p.slow t / p.scale t

lemma slow_nonneg (t : ℝ) : 0 ≤ p.slow t := add_nonneg p.hm (sq_nonneg _)

lemma slow_pos {t : ℝ} (ht : 0 < t) : 0 < p.slow t :=
  add_pos_of_nonneg_of_pos p.hm (sq_pos_of_pos ht)

lemma fast_pos (t : ℝ) : 0 < p.fast t :=
  Real.sqrt_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) p.hc)

lemma fast_sq (t : ℝ) : p.fast t ^ 2 = p.slow t ^ 2 + p.c :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) p.hc.le)

lemma ratio_nonneg (t : ℝ) : 0 ≤ p.ratio t :=
  div_nonneg (add_nonneg (p.slow_nonneg t) p.hm)
    (add_pos (p.fast_pos t) (p.fast_pos 0)).le

lemma scale_pos (t : ℝ) : 0 < p.scale t :=
  Real.sqrt_pos_of_pos (mul_pos two_pos
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg p.hr (p.ratio_nonneg t))))

lemma increment (t : ℝ) : p.fast t - p.fast 0 = t^2 * p.ratio t := by
  unfold ratio
  rw [← mul_div_assoc, eq_div_iff (add_pos (p.fast_pos t) (p.fast_pos 0)).ne']
  rw [mul_comm, ← sq_sub_sq, p.fast_sq, p.fast_sq]
  unfold slow
  ring

/-- The field square measures the sum of both current-weighted speed increments. -/
lemma critical_sq (t : ℝ) :
    p.critical t ^ 2 = 2 * (t^2 + p.r * (p.fast t - p.fast 0)) := by
  rw [p.increment, critical, mul_pow, scale, Real.sq_sqrt]
  · ring
  · exact mul_nonneg two_pos.le (add_nonneg one_pos.le (mul_nonneg p.hr (p.ratio_nonneg t)))

lemma ds (t : ℝ) : HasDerivAt p.slow (2*t) t := by
  unfold slow
  simpa using! (((hasDerivAt_id' t).pow 2).const_add p.m)

lemma df (t : ℝ) : HasDerivAt p.fast (2*t*p.slow t / p.fast t) t := by
  have h := (((p.ds t).pow 2).add_const p.c).sqrt
    (add_pos_of_nonneg_of_pos (sq_nonneg _) p.hc).ne'
  unfold fast
  convert h using 1
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]
  ring

lemma smooth (t : ℝ) : DifferentiableAt ℝ p.scale t := by
  have h := ((p.ds t).add_const p.m).div ((p.df t).add_const (p.fast 0))
    (add_pos (p.fast_pos t) (p.fast_pos 0)).ne'
  exact ((((h.const_mul p.r).const_add 1).const_mul 2).sqrt
    (mul_pos two_pos (add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg p.hr (p.ratio_nonneg t)))).ne').differentiableAt

lemma cont : Continuous p.weight := by
  have s : Continuous p.slow := continuous_iff_continuousAt.mpr fun t => (p.ds t).continuousAt
  have g : Continuous p.scale := continuous_iff_continuousAt.mpr fun t => (p.smooth t).continuousAt
  exact (s.const_mul 2).div g fun t => (p.scale_pos t).ne'

end Profile

/-! ## B. Branch equations -/

variable {p : Profile} {k T : ℝ} {x a : ℝ → ℝ}

/-- A monotone branch in the speed coordinate. Multiplying Gauss by the speeds
avoids dividing by an endpoint speed. Both speeds are positive on the open interval. -/
structure Branch (p : Profile) (k T : ℝ) (x a : ℝ → ℝ) : Prop where
  amplitude : 0 < k
  span : 0 < T
  origin : x 0 = 0
  cx : ContinuousOn x (Icc 0 T)
  ca : ContinuousOn a (Icc 0 T)
  dx : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ x t
  da : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ a t
  sign : ∀ t ∈ Ioo 0 T, 0 < a t
  work : ∀ t ∈ Ioo 0 T, a t * deriv x t = 2*t*p.slow t
  gauss : ∀ t ∈ Ioo 0 T, deriv a t * p.slow t * p.fast t =
    k^2 * (p.fast t + p.r * p.slow t) * deriv x t

/-- The spatial coordinate is strictly increasing even for a zero endpoint speed. -/
lemma Branch.ordered (h : Branch p k T x a) : StrictMonoOn x (Icc 0 T) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) h.cx
  rw [interior_Icc]
  intro u hu
  apply pos_of_mul_pos_right _ (h.sign u hu).le
  rw [h.work u hu]
  exact mul_pos (mul_pos two_pos hu.1) (p.slow_pos hu.1)

/-- Both kinetic energies respond to the same field. -/
lemma Branch.fastWork (h : Branch p k T x a) {u : ℝ} (hu : u ∈ Ioo 0 T) :
    HasDerivAt (fun t => p.fast t ^ 2 / 2) (a u * deriv x u) u := by
  simp_rw [p.fast_sq]
  rw [h.work u hu]
  convert (((p.ds u).pow 2).add_const p.c).div_const 2 using 1
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

/-- Gauss in density form. The sign of the returning velocity does not
change its positive contribution to charge density. -/
lemma Branch.density (h : Branch p k T x a) {u : ℝ} (hu : u ∈ Ioo 0 T) :
    deriv a u = (k^2 / p.slow u + p.r*k^2 / p.fast u) * deriv x u := by
  have hs := p.slow_pos hu.1
  have hf := p.fast_pos u
  field_simp
  linear_combination h.gauss u hu

lemma Profile.criticalRate (p : Profile) (t : ℝ) :
    HasDerivAt (fun u => p.critical u ^ 2)
      (4*t*(1 + p.r * p.slow t / p.fast t)) t := by
  simp_rw [p.critical_sq]
  convert ((((hasDerivAt_id' t).pow 2).fun_add
    (((p.df t).sub_const (p.fast 0)).const_mul p.r)).const_mul 2) using 1
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
  ring

lemma Branch.rate (h : Branch p k T x a) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun u => a u ^ 2)
      (k^2 * (4*t*(1 + p.r * p.slow t / p.fast t))) t := by
  convert (h.da t ht).hasDerivAt.pow 2 using 1
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hf := p.fast_pos t
  have hs := p.slow_pos ht.1
  field_simp
  apply mul_right_cancel₀ hs.ne'
  linear_combination -2*a t * h.gauss t ht - 2*k^2*(p.fast t + p.r*p.slow t) * h.work t ht

/-- First integral with both counterpropagating charge densities present. -/
lemma Branch.invariant (h : Branch p k T x a) {t : ℝ} (ht : t ∈ Icc 0 T) :
    a t ^ 2 = a 0 ^ 2 + (k * p.critical t)^2 := by
  rcases ht.1.eq_or_lt with e | e
  · simp [← e, Profile.critical]
  let f := fun u => a u ^ 2 - k^2 * p.critical u ^ 2
  have c : ContinuousOn f (Icc 0 t) :=
    ((h.ca.mono (Icc_subset_Icc_right ht.2)).pow 2).sub
      (continuousOn_const.mul (fun u _ => (p.criticalRate u).continuousAt.continuousWithinAt))
  have d (u) (hu : u ∈ Ioo 0 t) : HasDerivAt f 0 u := by
    have hr := (h.rate (t := u) ⟨hu.1, hu.2.trans_le ht.2⟩).fun_sub
      ((p.criticalRate u).const_mul (k^2))
    rw [sub_self] at hr
    exact hr
  obtain ⟨_, _, he⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) e c d
  have he' := (eq_div_iff (sub_ne_zero.mpr e.ne')).mp he
  simp only [f, Profile.critical, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, sub_zero] at he'
  unfold Profile.critical
  linarith

/-! ## C. Sharp distance bound -/

/-- Dimensionless length at unit slow current. The integrand is regular at zero. -/
def Profile.length (p : Profile) (T : ℝ) := ∫ t in (0:ℝ)..T, p.weight t

lemma Profile.dLength (p : Profile) (t : ℝ) :
    HasDerivAt p.length (p.weight t) t :=
  intervalIntegral.integral_hasDerivAt_right (p.cont.intervalIntegrable 0 t)
    p.cont.aestronglyMeasurable.stronglyMeasurableAtFilter p.cont.continuousAt

lemma Profile.length_pos (p : Profile) (hT : 0 < T) : 0 < p.length T := by
  obtain ⟨u, hu, e⟩ := exists_hasDerivAt_eq_slope p.length p.weight hT
    (fun t _ => (p.dLength t).continuousAt.continuousWithinAt) (fun t _ => p.dLength t)
  have h : 0 < p.weight u := div_pos (mul_pos two_pos (p.slow_pos hu.1)) (p.scale_pos u)
  rw [e, show p.length 0 = 0 by simp [length], sub_zero, sub_zero] at h
  simpa using (lt_div_iff₀ hT).mp h

/-- The same interior point compares the two lengths and detects equality. -/
lemma Branch.compare (h : Branch p k T x a) :
    ∃ u ∈ Ioo 0 T, (p.length T - k*x T) * a u =
      T * p.weight u * (a u - k*p.critical u) := by
  let f := fun u => p.length u - k*x u
  have c : ContinuousOn f (Icc 0 T) :=
    (show ContinuousOn p.length _ from fun t _ =>
      (p.dLength t).continuousAt.continuousWithinAt).sub (h.cx.const_mul k)
  obtain ⟨u, hu, e⟩ := exists_hasDerivAt_eq_slope f
    (fun t => p.weight t - k*deriv x t) h.span c
    (fun t ht => (p.dLength t).fun_sub ((h.dx t ht).hasDerivAt.const_mul k))
  have e' := (eq_div_iff (sub_ne_zero.mpr h.span.ne')).mp e
  simp only [f, h.origin, mul_zero, sub_zero, show p.length 0 = 0 by simp [Profile.length]] at e'
  have w : p.weight u * p.critical u = 2*u*p.slow u := by
    unfold Profile.weight Profile.critical
    have := p.scale_pos u
    field_simp
  refine ⟨u, hu, ?_⟩
  linear_combination -a u * e' - T*k * (h.work u hu - w)

/-- Sharp amplitude bound. Equality occurs precisely at zero inner field. -/
lemma Branch.bound (h : Branch p k T x a) :
    k*x T ≤ p.length T ∧ (k*x T = p.length T ↔ a 0 = 0) := by
  obtain ⟨u, hu, e⟩ := h.compare
  have ca := h.sign u hu
  have cw : 0 < p.weight u := div_pos (mul_pos two_pos (p.slow_pos hu.1)) (p.scale_pos u)
  have cc : 0 < k*p.critical u := mul_pos h.amplitude (mul_pos hu.1 (p.scale_pos u))
  have inv := h.invariant (t := u) (Ioo_subset_Icc_self hu)
  have f : (p.length T - k*x T) * (a u * (a u + k*p.critical u)) =
      T * p.weight u * a 0^2 := by
    linear_combination (a u + k*p.critical u)*e + T*p.weight u*inv
  have pos := mul_pos ca (add_pos ca cc)
  have ht := mul_pos h.span cw
  constructor
  · exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right pos).mp
      (f.symm ▸ mul_nonneg ht.le (sq_nonneg (a 0))))
  · constructor
    · intro eq
      rw [eq, sub_self, zero_mul] at f
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp f.symm).resolve_left ht.ne')
    · intro eq
      rw [eq, sq, mul_zero, mul_zero] at f
      exact (sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_right pos.ne')).symm

lemma Profile.dCritical (p : Profile) (u : ℝ) :
    DifferentiableAt ℝ p.critical u :=
  differentiableAt_id.mul (p.smooth u)

/-- The field derivative of the extremal branch satisfies the two-stream law. -/
lemma Profile.fieldLaw (p : Profile) {u : ℝ} (hu : 0 < u) :
    deriv p.critical u * p.slow u * p.fast u =
      (p.fast u + p.r*p.slow u) * p.weight u := by
  have e := ((p.dCritical u).hasDerivAt.pow 2).unique (p.criticalRate u)
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at e
  have hf := p.fast_pos u
  have hs := p.scale_pos u
  unfold critical at e
  unfold weight critical
  field_simp at e ⊢
  linear_combination p.slow u / 2 * e

/-- Zero initial field realizes the length bound for every positive current scale. -/
lemma attain (p : Profile) (hk : 0 < k) (ht : 0 < T) :
    Branch p k T (fun t => p.length t / k) (fun t => k*p.critical t) := by
  have dx (u : ℝ) := (p.dLength u).div_const k
  have da (u : ℝ) := (p.dCritical u).hasDerivAt.const_mul k
  refine ⟨hk, ht, by simp [Profile.length], fun u _ =>
    (dx u).continuousAt.continuousWithinAt, fun u _ =>
    (da u).continuousAt.continuousWithinAt, fun u _ => (dx u).differentiableAt,
    fun u _ => (da u).differentiableAt, fun u hu =>
    mul_pos hk (mul_pos hu.1 (p.scale_pos u)), ?_, ?_⟩
  · intro u _
    rw [(dx u).deriv]
    unfold Profile.critical Profile.weight
    have := p.scale_pos u
    field_simp
  · intro u hu
    rw [(dx u).deriv, (da u).deriv]
    field_simp
    simpa only [mul_comm p.r] using p.fieldLaw hu.1

/-- The maximum slow current for a prescribed gap. -/
lemma fixedGap (p : Profile) (ht : 0 < T) {d : ℝ} (hd : 0 < d) :
    IsGreatest {j : ℝ | ∃ (k : ℝ) (x a : ℝ → ℝ),
      Branch p k T x a ∧ x T = d ∧ j = k^2} ((p.length T / d)^2) := by
  have hl := p.length_pos ht
  refine ⟨⟨_, _, _, attain p (div_pos hl hd) ht, ?_, rfl⟩, ?_⟩
  · field_simp
  · rintro _ ⟨z, y, b, h, e, rfl⟩
    have hle := h.bound.1
    rw [e] at hle
    exact pow_le_pow_left₀ h.amplitude.le ((le_div_iff₀ hd).mpr hle) 2

/-- If the fast stream goes forward and the slower one returns, the net
current is the difference of the magnitudes. This version fixes their ratio. -/
lemma reflected (p : Profile) (ht : 0 < T) {d : ℝ} (hd : 0 < d) (hr : 1 ≤ p.r) :
    IsGreatest {j : ℝ | ∃ (k : ℝ) (x a : ℝ → ℝ),
      Branch p k T x a ∧ x T = d ∧ j = p.r*k^2 - k^2}
      ((p.r - 1) * (p.length T / d)^2) := by
  obtain ⟨⟨z, y, b, h, e, he⟩, upper⟩ := fixedGap p ht hd
  refine ⟨⟨z, y, b, h, e, by rw [he]; ring⟩, ?_⟩
  rintro _ ⟨w, X, A, H, E, rfl⟩
  rw [← sub_one_mul]
  exact mul_le_mul_of_nonneg_left (upper ⟨w, X, A, H, E, rfl⟩) (sub_nonneg.mpr hr)

end TwoStream
