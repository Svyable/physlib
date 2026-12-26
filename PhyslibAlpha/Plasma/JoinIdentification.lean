/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.BoundaryReflection
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Identifying the return fraction from the join
The measured partition of a planar gap can replace both exterior field probes.

## i. Overview

At equal branch lengths a mean value argument produces a common interior
speed at which the two density mixtures agree in a weighted current.
The weights on both sides are positive. Equal incident currents then
force the return and fast currents to agree separately.

## ii. Key results

* `oneProbe` recovers the fraction when the fast current is known.
* `identify` proves uniqueness with a measured join and no field readings.

## iii. Table of contents

- A. One exterior reading
- B. Equal length comparison
- C. Identifiability
- D. Position sensitivity

## iv. References

The speed parametrization and normalization follow BoundaryReflection.
-/

@[expose] public section
noncomputable section
namespace TwoStream.VirtualCathode.Location
open Set

/-! ## A. One exterior reading -/

variable {s z : Shape} {k j d : ℝ} {x a y b X A Y B : ℝ → ℝ}

/-- Either normalized reading suffices if the fast current is metered. -/
lemma oneProbe (h : Joined s k d x a y b) :
    let I := s.incident k
    let F := s.r*k^2
    s.back k / I = (reading s.l (a s.l) - I - coefficient s.c s.l * F) / I ∧
    s.back k / I = (I + coefficient s.c s.u * F - reading s.u (b s.u)) / I := by
  dsimp only
  rw [h.readings.1, h.readings.2]
  constructor <;> ring

/-! ## B. Equal length comparison -/

variable {p q : Profile} {T : ℝ}

/-- At equal lengths a common interior coordinate matches the distance derivatives. -/
lemma commonRate (ht : 0 < T) (e : p.length T / k = q.length T / j) :
    ∃ t ∈ Ioo 0 T, p.weight t / k = q.weight t / j := by
  let f := fun u => p.length u / k - q.length u / j
  have df (u : ℝ) : HasDerivAt f (p.weight u / k - q.weight u / j) u :=
    ((p.dLength u).div_const k).fun_sub ((q.dLength u).div_const j)
  obtain ⟨t,hm,he⟩ := exists_hasDerivAt_eq_slope f
    (fun u => p.weight u / k - q.weight u / j) ht
    (fun u _ => (df u).continuousAt.continuousWithinAt) (fun u _ => df u)
  have h0 : f 0 = 0 := by simp [f, Profile.length]
  have hT : f T = 0 := sub_eq_zero.mpr e
  rw [h0,hT,sub_self,zero_div] at he
  exact ⟨t,hm,sub_eq_zero.mp he⟩

lemma square (p : Profile) (hm : p.m = 0) (t k : ℝ) :
    (p.scale t * k)^2 = 2*(k^2 + coefficient p.c t * (p.r*k^2)) := by
  have hr : p.ratio t = coefficient p.c t := by
    simp [Profile.ratio, Profile.fast, Profile.slow, hm, coefficient]
  rw [mul_pow, Profile.scale, Real.sq_sqrt, hr]
  · ring
  · exact mul_nonneg two_pos.le (add_nonneg one_pos.le (mul_nonneg p.hr (p.ratio_nonneg t)))

/-- Equal physical lengths match a positive mixture of the two currents. -/
lemma mixture (hp : p.m = 0) (hq : q.m = 0) (hc : p.c = q.c)
    (hk : 0 < k) (hj : 0 < j) (ht : 0 < T) (e : p.length T / k = q.length T / j) :
    ∃ α : ℝ, 0 < α ∧ k^2 + α*(p.r*k^2) = j^2 + α*(q.r*j^2) := by
  obtain ⟨t,hm,he⟩ := commonRate ht e
  have h1 := p.scale_pos t
  have h2 := q.scale_pos t
  have h3 := hm.1
  simp only [Profile.weight, Profile.slow, hp, hq, zero_add] at he
  field_simp at he
  have eq : p.scale t * k = q.scale t * j := by linarith
  have es := congrArg (fun w : ℝ => w^2) eq
  rw [square p hp, square q hq, hc] at es
  exact ⟨_,coefficient_pos q.hc hm.1,by linarith⟩

/-! ## C. Identifiability -/

lemma branchLength (h : Branch p k T x a) (hz : a 0 = 0) :
    p.length T / k = x T :=
  (div_eq_iff h.amplitude.ne').mpr (by rw [← h.bound.2.mpr hz, mul_comm])

/-- Interior position, total gap, incident current and speed data determine
both the reflection fraction and the fast current, without either field. -/
lemma identify (h : Joined s k d x a y b) (g : Joined z j d X A Y B)
    (hl : s.l = z.l) (hu : s.u = z.u) (hc : s.c = z.c)
    (hi : s.incident k = z.incident j) (hx : x s.l = X z.l) :
    s.back k / s.incident k = z.back j / z.incident j ∧
      s.r*k^2 = z.r*j^2 ∧ k = j := by
  have el := (branchLength h.left h.traces.1).trans
    (hx.trans (branchLength g.left g.traces.1).symm)
  have hy : y s.u = Y z.u := by linarith [h.gap,g.gap]
  have er := (branchLength h.right h.traces.2).trans
    (hy.trans (branchLength g.right g.traces.2).symm)
  rw [hl] at el
  rw [hu] at er
  obtain ⟨α,ha,ea⟩ := mixture (p := s.left) (q := z.left) rfl rfl hc
    h.left.amplitude g.left.amplitude z.hl el
  obtain ⟨β,hb,eb⟩ := mixture (p := s.right) (q := z.right) rfl rfl hc
    h.right.amplitude g.right.amplitude z.hu er
  rw [(s.currents k).2.2, (z.currents j).2.2, (s.currents k).2.1, (z.currents j).2.1] at ea
  change k^2 + β*(s.r*k^2) = j^2 + β*(z.r*j^2) at eb
  change s.incident k + s.back k + α*(s.r*k^2) =
    z.incident j + z.back j + α*(z.r*j^2) at ea
  rw [hi] at ea
  have hi' := hi
  unfold Shape.incident at hi'
  have hf : s.r*k^2 = z.r*j^2 := by
    apply mul_left_cancel₀ (add_pos ha hb).ne'
    linear_combination ea + eb - hi'
  rw [hf] at ea eb
  have he : k = j := by nlinarith [h.right.amplitude, g.right.amplitude]
  exact ⟨by rw [hi, show s.back k = z.back j by linarith],hf,he⟩

/-! ## D. Position sensitivity -/

/-- A change of the return fraction by ε moves the monoenergetic join
by at most ε/2 of the gap. The injection and entrance speed stay fixed. -/
lemma displacement (h : Joined s k d x a y b) (g : Joined z j d X A Y B)
    (hl : s.l = z.l) (hc : s.c = z.c) (hi : s.incident k = z.incident j)
    (hs : s.r = 0) (hz : z.r = 0) :
    2 * |x s.l - X z.l| ≤ d * |s.back k / s.incident k - z.back j / z.incident j| := by
  have e : s.left = z.left := by simp [Shape.left, hs, hz, hc]
  have t := h.left.bound.2.mpr h.traces.1
  rw [hl, e, ← g.left.bound.2.mpr g.traces.1] at t
  have t1 : s.q*k*x s.l = z.q*j*X z.l := by rw [hl]; exact t
  have u := congrArg (fun w : ℝ => w^2) t1
  change (s.q*k*x s.l)^2 = (z.q*j*X z.l)^2 at u
  rw [mul_pow, mul_pow (z.q*j), (s.currents k).2.1, (z.currents j).2.1] at u
  change (s.incident k + s.back k)*x s.l^2 =
    (z.incident j + z.back j)*X z.l^2 at u
  rw [hi] at u ⊢
  have ip := z.incident_pos g.right.amplitude
  have pos := h.location.2.2
  have pos' := g.location.2.2
  have bk := (s.currents k).1
  have bj := (z.currents j).1
  rw [← sub_div, abs_div, abs_of_pos ip, ← mul_div_assoc, le_div_iff₀ ip]
  rcases le_total (x s.l) (X z.l) with le | le
  · rw [abs_of_nonpos (sub_nonpos.mpr le)]
    apply le_of_mul_le_mul_right _ pos.1
    have hs' := mul_le_mul_of_nonneg_left (le_abs_self (s.back k-z.back j))
      (sq_nonneg (x s.l))
    have ht := mul_nonneg (abs_nonneg (s.back k-z.back j))
      (mul_nonneg (sub_nonneg.mpr pos.2.le) pos.1.le)
    have hv := mul_nonneg bj (sub_nonneg.mpr (pow_le_pow_left₀ pos.1.le le 2))
    linarith [mul_nonneg ip.le (sq_nonneg (X z.l-x s.l))]
  · rw [abs_of_nonneg (sub_nonneg.mpr le)]
    apply le_of_mul_le_mul_right _ pos'.1
    have hs' := mul_le_mul_of_nonneg_left (neg_le_abs (s.back k-z.back j))
      (sq_nonneg (X z.l))
    have ht := mul_nonneg (abs_nonneg (s.back k-z.back j))
      (mul_nonneg (sub_nonneg.mpr pos'.2.le) pos'.1.le)
    have hv := mul_nonneg bk (sub_nonneg.mpr (pow_le_pow_left₀ pos'.1.le le 2))
    linarith [mul_nonneg ip.le (sq_nonneg (X z.l-x s.l))]

end TwoStream.VirtualCathode.Location
