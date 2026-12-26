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
# Regular turning points of the slow stream
A nonzero field at reversal makes the critical current a strict upper bound.

## i. Overview

The slow velocity changes sign while the fast stream continues. The normalized
field at the turn is B > 0. Signed slow velocity is a regular parameter for
the trajectory. A separate speed coordinate compares the length with that
of a virtual cathode. The two slow directions carry equal currents.

## ii. Key results

* `motion` verifies the characteristic equations through the reversal.
* `branch` realizes a nonzero field solution with both densities.
* `shortfall` bounds the difference from the zero field length.

## iii. Table of contents

- A. Regular trajectory
- B. The spatial branch
- C. Sharpness at fixed gap

## iv. References

See the branch equations in TwoStream.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Turn
open Set Real

/-! ## A. Regular trajectory -/

variable (p : Profile) (B : ℝ)

/-- Field magnitude divided by the slow current amplitude. -/
def strength (t : ℝ) := √(B^2 + p.critical t ^ 2)

/-- Field in signed velocity coordinates, normalized to unit amplitude. -/
def force (v : ℝ) := strength p B (√|v|)

/-- Signed time measured from the turning point at unit amplitude. -/
def clock (v : ℝ) := ∫ w in (0:ℝ)..v, 1 / force p B w

/-- Distance from the turning point at unit amplitude. -/
def distance (v : ℝ) := ∫ w in (0:ℝ)..v, w / force p B w

variable {B} {k T : ℝ}

lemma positive (hb : 0 < B) (t : ℝ) : 0 < strength p B t :=
  sqrt_pos_of_pos (add_pos_of_pos_of_nonneg (sq_pos_of_pos hb) (sq_nonneg _))

lemma smooth (hb : 0 < B) (t : ℝ) : DifferentiableAt ℝ (strength p B) t :=
  ((((p.dCritical t).hasDerivAt.pow 2).const_add (B^2)).sqrt
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos hb) (sq_nonneg _)).ne').differentiableAt

lemma cont (hb : 0 < B) : Continuous (force p B) :=
  (show Continuous (strength p B) from continuous_iff_continuousAt.mpr
    fun t => (smooth p hb t).continuousAt).comp continuous_id.abs.sqrt

lemma positionRate (hb : 0 < B) (v : ℝ) :
    HasDerivAt (distance p B) (v / force p B v) v := by
  have c := continuous_id.div (cont p hb) (fun w => (positive p hb (√|w|)).ne')
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

/-- Time increases with signed velocity. The equations dx = v dt and
dv = a dt hold on both sides and at v = 0 after scaling to amplitude k. -/
lemma motion (hb : 0 < B) (hk : 0 < k) (v : ℝ) :
    ∃ τ : ℝ, 0 < τ ∧ HasDerivAt (fun w => clock p B w / k) τ v ∧
      HasDerivAt (fun w => distance p B w / k) (v * τ) v ∧
      k * force p B v * τ = 1 := by
  have h (w : ℝ) : 0 < force p B w := positive p hb _
  have c : Continuous (fun w => 1 / force p B w) :=
    continuous_const.div (cont p hb) (fun w => (h w).ne')
  have d : HasDerivAt (clock p B) (1 / force p B v) v :=
    intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
      c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  refine ⟨_, div_pos (div_pos one_pos (h v)) hk, d.div_const k, ?_, ?_⟩
  · convert (positionRate p hb v).div_const k using 1
    ring
  · have := h v
    field_simp

/-- The two legs occupy the same positions, with opposite velocities. -/
lemma retrace (hb : 0 < B) (v : ℝ) (hv : 0 < v) :
    distance p B (-v) = distance p B v := by
  let f := fun w => distance p B (-w) - distance p B w
  have d (w : ℝ) : HasDerivAt f 0 w := by
    have e : force p B (-w) = force p B w := by simp [force]
    have z := ((positionRate p hb (-w)).comp w (hasDerivAt_id' w).neg).fun_sub
      (positionRate p hb w)
    rw [e, neg_div, mul_neg, mul_one, neg_neg, sub_self] at z
    exact z
  obtain ⟨_,_,hz⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hv
    (fun w _ => (d w).continuousAt.continuousWithinAt) (fun w _ => d w)
  have he := (eq_div_iff (sub_ne_zero.mpr hv.ne')).mp hz
  exact sub_eq_zero.mp (by simpa [f] using he.symm)

/-! ## B. The spatial branch -/

lemma law (hb : 0 < B) (t : ℝ) :
    deriv (strength p B) t * strength p B t * p.fast t =
      2*t*(p.fast t + p.r*p.slow t) := by
  have iden : (fun u => strength p B u ^ 2) = fun u => B^2 + p.critical u ^ 2 := by
    funext u
    exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have e := (smooth p hb t).hasDerivAt.pow 2
  change HasDerivAt (fun u => strength p B u ^ 2) _ t at e
  rw [iden] at e
  have z := e.unique ((p.criticalRate t).const_add (B^2))
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at z
  have hf := p.fast_pos t
  field_simp at z
  linarith

/-- Solutions for arbitrary positive field at the reversal. -/
lemma branch (hm : p.m = 0) (hb : 0 < B) (hk : 0 < k) (ht : 0 < T) :
    Branch p k T (fun t => distance p B (t^2) / k) (fun t => k * strength p B t) := by
  have dx (t : ℝ) : HasDerivAt (fun u => distance p B (u^2) / k)
      ((t^2 / force p B (t^2) * (2*t))/k) t := by
    simpa [Function.comp_def] using!
      ((positionRate p hb (t^2)).comp t ((hasDerivAt_id' t).pow 2)).div_const k
  have da (t : ℝ) := (smooth p hb t).hasDerivAt.const_mul k
  refine ⟨hk, ht, by simp [distance], fun t _ => (dx t).continuousAt.continuousWithinAt,
    fun t _ => (da t).continuousAt.continuousWithinAt, fun t _ => (dx t).differentiableAt,
    fun t _ => (da t).differentiableAt, fun t _ => mul_pos hk (positive p hb t), ?_, ?_⟩
  · intro t h
    rw [(dx t).deriv, force, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq h.1.le,
      Profile.slow, hm, zero_add]
    have := positive p hb t
    field_simp
  · intro t h
    rw [(dx t).deriv, (da t).deriv, force, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq h.1.le]
    have := positive p hb t
    have hs : p.slow t = t^2 := by simp [Profile.slow, hm]
    have he := law p hb t
    rw [hs] at he ⊢
    have hpos := h.1
    field_simp
    linarith

/-! ## C. Sharpness at fixed gap -/

lemma strength_zero (hb : 0 < B) : strength p B 0 = B := by
  simp [strength, Profile.critical, Real.sqrt_sq hb.le]

lemma shortfallRate (hm : p.m = 0) (hb : 0 < B) {u : ℝ} (hu : 0 < u) :
    p.weight u * (strength p B u - p.critical u) ≤
      u * B * strength p B u := by
  have hc : 0 < p.critical u := mul_pos hu (p.scale_pos u)
  have ha := positive p hb u
  have hs : strength p B u ^ 2 = B^2 + p.critical u ^ 2 :=
    sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have h1 : p.critical u ≤ strength p B u := by nlinarith [sq_nonneg B]
  have h2 : strength p B u - p.critical u ≤ B := by nlinarith [mul_pos hb hc]
  have hw : 0 ≤ p.weight u :=
    div_nonneg (mul_nonneg two_pos.le (p.slow_nonneg u)) (p.scale_pos u).le
  have hw' : p.weight u ≤ u * p.critical u := by
    rw [Profile.weight, div_le_iff₀ (p.scale_pos u), Profile.slow, hm, zero_add]
    apply le_of_mul_le_mul_left _ hu
    have he := p.critical_sq u
    rw [p.increment] at he
    have hn := mul_nonneg p.hr (p.ratio_nonneg u)
    unfold Profile.critical at he ⊢
    nlinarith [mul_nonneg (sq_nonneg u) hn]
  calc
    _ ≤ p.weight u * B := mul_le_mul_of_nonneg_left h2 hw
    _ ≤ (u * strength p B u) * B :=
      mul_le_mul_of_nonneg_right (hw'.trans (mul_le_mul_of_nonneg_left h1 hu.le)) hb.le
    _ = _ := by ring

/-- At unit amplitude the length deficit is positive and at most B T². -/
lemma shortfall (hm : p.m = 0) (hb : 0 < B) (ht : 0 < T) :
    0 < p.length T - distance p B (T^2) ∧
      p.length T - distance p B (T^2) ≤ T^2*B := by
  have h := branch p hm hb one_pos ht
  have hl := h.bound
  obtain ⟨u, hu, e⟩ := h.compare
  simp only [div_one, one_mul, strength_zero p hb] at hl e
  refine ⟨sub_pos.mpr (lt_of_le_of_ne hl.1 (mt hl.2.mp hb.ne')), ?_⟩
  apply le_of_mul_le_mul_right _ (positive p hb u)
  rw [e, mul_assoc]
  calc
    _ ≤ T * (u * B * strength p B u) :=
      mul_le_mul_of_nonneg_left (shortfallRate p hm hb hu.1) ht.le
    _ ≤ T * (T * B * strength p B u) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hu.2.le hb.le) (positive p hb u).le) ht.le
    _ = _ := by ring

/-- Admissible one-direction current at a regular reversal. The gross slow
charge current k² consists of identical incident and reflected magnitudes. -/
def currents (p : Profile) (T d : ℝ) : Set ℝ :=
  {j | ∃ (k : ℝ) (x a : ℝ → ℝ), Branch p k T x a ∧ x T = d ∧ 0 < a 0 ∧ j = k^2/2}

variable {d : ℝ}

/-- A regular turn always falls strictly short of the virtual-cathode limit. -/
lemma strict (hd : 0 < d) {j : ℝ} (hj : j ∈ currents p T d) :
    j < (p.length T / d)^2 / 2 := by
  obtain ⟨k, x, a, h, e, ha, rfl⟩ := hj
  have z := lt_of_le_of_ne h.bound.1 (mt h.bound.2.mp ha.ne')
  rw [e] at z
  have hk := (lt_div_iff₀ hd).mpr z
  exact div_lt_div_of_pos_right (pow_lt_pow_left₀ hk h.amplitude.le (by decide)) two_pos

/-- Every smaller amplitude can be exceeded by a regular turn at the same gap. -/
lemma approach (hm : p.m = 0) (ht : 0 < T) (hd : 0 < d)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z < p.length T / d) :
    ∃ k : ℝ, z < k ∧ k^2/2 ∈ currents p T d := by
  let B := (p.length T - z*d) / (2*T^2)
  have hb : 0 < B := div_pos (sub_pos.mpr ((lt_div_iff₀ hd).mp hz')) (by positivity)
  have e : T^2 * B = (p.length T - z*d)/2 := by unfold B; field_simp
  have h := (shortfall p hm hb ht).2
  rw [e] at h
  let k := distance p B (T^2) / d
  have hx : z < k := (lt_div_iff₀ hd).mpr (by linarith [(lt_div_iff₀ hd).mp hz'])
  have hk := hz.trans_lt hx
  refine ⟨k, hx, k, _, _, branch p hm hb hk ht, ?_, mul_pos hk (positive p hb 0), rfl⟩
  rw [div_eq_iff hk.ne', mul_comm d]
  exact ((div_eq_iff hd.ne').mp (show k = _ from rfl))

/-- The regular turning current has a sharp supremum, never a maximum. -/
lemma supremum (hm : p.m = 0) (ht : 0 < T) (hd : 0 < d) :
    IsLUB (currents p T d) ((p.length T / d)^2 / 2) := by
  refine ⟨fun _ hj => (strict p hd hj).le, ?_⟩
  intro b hb
  have h := div_pos (p.length_pos ht) hd
  obtain ⟨k,hk,he⟩ := approach p hm ht hd le_rfl h
  have h0 : 0 ≤ 2*b := by linarith [hb he, sq_nonneg k]
  by_contra! hn
  have hs := Real.sq_sqrt h0
  have z : √(2*b) < p.length T / d := by nlinarith [Real.sqrt_nonneg (2*b)]
  obtain ⟨u,hu,he'⟩ := approach p hm ht hd (Real.sqrt_nonneg _) z
  nlinarith [hb he', Real.sqrt_nonneg (2*b)]

end TwoStream.Turn
