/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.CubicTransport
import Mathlib.Tactic.Positivity

/-!
# Interval charge stability from current extrema
A one sided current comparison at extremal field errors propagates initial interval charge.

## i. Overview

D and J are signed field and current differences. Gauss and continuity
give the time derivative of each oriented interval charge as incoming
minus outgoing current. Only pairs realizing the largest charge need a
current inequality. This is an extra dynamical hypothesis. Negative L
gives decay. No phase density or velocity derivative is used.

## ii. Key results

* `propagate` bounds every interval by an exponential times the initial budget.
* `turn` obtains cubic tracking at common voltage.

## iii. Table of contents

- A. Current comparison
- B. Interval propagation
- C. Zero displacement

## iv. References

The endpoint argument uses KineticTracking and the inverse estimate uses CubicTransport.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Charge
open Set Filter Real Topology VirtualCathode

/-! ## A. Current comparison -/

variable {T d L ε t c : ℝ} {D J : ℝ → ℝ → ℝ}

/-- Balance acts only on interval charges. The feedback inequality is tested
at a minimum and a maximum of D at the same instant. -/
structure Traces (D J : ℝ → ℝ → ℝ) (T d L : ℝ) : Prop where
  cont : Continuous (fun z : ℝ × ℝ => D z.1 z.2)
  balance : ∀ s ∈ Ioc 0 T, ∀ x ∈ Icc 0 d, ∀ y ∈ Icc 0 d,
    HasDerivAt (fun u => D u y - D u x) (J s x - J s y) s
  feedback : ∀ s ∈ Ioc 0 T, ∀ x ∈ Icc 0 d, ∀ y ∈ Icc 0 d,
    (∀ z ∈ Icc 0 d, D s x ≤ D s z) → (∀ z ∈ Icc 0 d, D s z ≤ D s y) →
    J s x - J s y ≤ L * (D s y - D s x)

/-- A monotone current response after adding L times the field suffices. -/
lemma ordered (j f : ℝ → ℝ) (L : ℝ)
    (law : ∀ x ∈ Icc 0 d, ∀ y ∈ Icc 0 d,
      f x ≤ f y → j x + L*f x ≤ j y + L*f y)
    {x y : ℝ} (hx : x ∈ Icc 0 d) (hy : y ∈ Icc 0 d)
    (lo : ∀ z ∈ Icc 0 d, f x ≤ f z) :
    j x - j y ≤ L * (f y - f x) := by
  linarith [law x hx y hy (lo y hy)]

/-! ## B. Interval propagation -/

lemma strict (h : Traces D J T d L) (hc : L < c) (he : 0 ≤ ε)
    (initial : ∀ x ∈ Icc 0 d, ∀ y ∈ Icc 0 d, D 0 y - D 0 x ≤ ε)
    (ht : t ∈ Icc 0 T) {a b : ℝ} (ha : a ∈ Icc 0 d) (hb : b ∈ Icc 0 d) :
    (D t b - D t a) * exp (-(c*t)) ≤ ε := by
  let F := fun z : ℝ × ℝ × ℝ => (D z.1 z.2.2 - D z.1 z.2.1) * exp (-(c*z.1))
  have cf : Continuous F :=
    ((h.cont.comp (continuous_fst.prodMk continuous_snd.snd)).sub
      (h.cont.comp (continuous_fst.prodMk continuous_snd.fst))).mul
        (Real.continuous_exp.comp ((continuous_const (y := c)).mul continuous_fst).neg)
  let B := Icc (0:ℝ) T ×ˢ (Icc (0:ℝ) d ×ˢ Icc (0:ℝ) d)
  have compact : IsCompact B := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have mem : (t,a,b) ∈ B := ⟨ht,ha,hb⟩
  obtain ⟨⟨s,x,y⟩,⟨hs,hx,hy⟩,mx⟩ := compact.exists_isMaxOn ⟨_,mem⟩ cf.continuousOn
  refine (show F (t,a,b) ≤ F (s,x,y) from mx mem).trans ?_
  by_contra! big
  change ε < (D s y - D s x) * exp (-(c*s)) at big
  have pos := pos_of_mul_pos_left (he.trans_lt big) (exp_pos _).le
  have hs' : s ∈ Ioc 0 T := by
    refine ⟨hs.1.lt_of_ne ?_,hs.2⟩
    rintro rfl
    exact (initial x hx y hy).not_gt (by simpa using big)
  have cmp (u) (hu : u ∈ Icc 0 d) (v) (hv : v ∈ Icc 0 d) :
      D s v - D s u ≤ D s y - D s x :=
    le_of_mul_le_mul_right (show F (s,u,v) ≤ F (s,x,y) from
      mx (show (s,u,v) ∈ B from ⟨hs,hu,hv⟩)) (exp_pos _)
  have j := h.feedback s hs' x hx y hy (fun z hz => by linarith [cmp z hz y hy])
    (fun z hz => by linarith [cmp x hx z hz])
  have df := h.balance s hs' x hx y hy
  have ds := (hasDerivAt_id' (0:ℝ)).const_sub s
  have back := (show HasDerivAt (fun u => D u y - D u x) (J s x - J s y) (s-0)
    by simpa using df).comp (0:ℝ) ds
  have e := Kinetic.endpoint (back.fun_mul (ds.const_mul (-c)).exp) (by
    filter_upwards [Ioc_mem_nhdsGT hs'.1] with u hu
    simp only [Function.comp_apply,sub_zero,neg_mul]
    exact mx (show (s-u,x,y) ∈ B from
      ⟨⟨sub_nonneg.mpr hu.2,(sub_le_self _ hu.1.le).trans hs.2⟩,hx,hy⟩))
  simp only [Function.comp_apply,sub_zero] at e
  have bad := mul_lt_mul_of_pos_right (j.trans_lt (mul_lt_mul_of_pos_right hc pos))
    (exp_pos (-c*s))
  linarith

lemma propagate (h : Traces D J T d L) (he : 0 ≤ ε)
    (initial : ∀ x ∈ Icc 0 d, ∀ y ∈ Icc 0 d, D 0 y - D 0 x ≤ ε)
    (ht : t ∈ Icc 0 T) {a b : ℝ} (ha : a ∈ Icc 0 d) (hb : b ∈ Icc 0 d) :
    D t b - D t a ≤ ε * exp (L*t) := by
  have z : Tendsto (fun c : ℝ => ε * exp (c*t)) (𝓝[>] L) (𝓝 (ε * exp (L*t))) :=
    tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_id.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds))
  apply ge_of_tendsto z
  filter_upwards [self_mem_nhdsWithin] with c hc
  have e := strict h (show L < c from hc) he initial ht ha hb
  rw [exp_neg, ← div_eq_mul_inv] at e
  exact (div_le_iff₀ (exp_pos _)).mp e

/-! ## C. Zero displacement -/

lemma turn {s : Shape} {k : ℝ} {x a y b E : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (ref : Reference s k d x a y b E) (hd : 0 < d)
    (h : Traces (fun u z => E z - G u z) J T d L) (he : 0 ≤ ε)
    (initial : ∀ u ∈ Icc 0 d, ∀ v ∈ Icc 0 d, (E v - G 0 v) - (E u - G 0 u) ≤ ε)
    (ht : t ∈ Icc 0 T) (voltage : (∫ z in (0:ℝ)..d, E z - G t z) = 0)
    {w : ℝ} (hw : w ∈ Icc 0 d) (zero : G t w = 0) :
    6*k^4*|w - x s.l| ≤ (ε * exp (L*t))^3 := by
  have c : Continuous (fun z => E z - G t z) :=
    h.cont.comp (continuous_const.prodMk continuous_id')
  obtain ⟨u,hu,e⟩ := Singular.sample hd c voltage
  have l := propagate h he initial ht hw hu
  have r := propagate h he initial ht hu hw
  rw [zero,sub_zero,e] at l r
  refine (inverse ref hw).trans (pow_le_pow_left₀ (abs_nonneg _) ?_ 3)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end TwoStream.Charge
