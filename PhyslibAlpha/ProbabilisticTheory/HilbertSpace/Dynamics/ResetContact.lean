/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.ResetShape

/-!
# Uniqueness of the stationary reset spectrum
A double zero of the binary entropy slack determines the global minimum.

## i. Overview
The numerator of the second derivative is strictly convex. Applying the
mean value theorem twice rules out any competing nonpositive value.

## ii. Key results
* `contact_positive` proves strict separation away from a contact.
* `contact_unique` determines both the rate and the large eigenvalue.

## iii. Table of contents
* A. Binary slack
* B. Separation

## iv. References
Uses the spectral reduction and variations in ResetShape and ResetVariation.
-/

@[expose] public section
noncomputable section
open Real Set
namespace QuantumRelaxation.UniformReset

/-! ## A. Binary slack -/

/-- MLSI slack after grouping the small eigenvalues together. -/
def binarySlack (u t x : ℝ) := term u t x + term (1-u) t (1-x)

/-- First variation along the two-level spectrum. -/
def marginal (u t x : ℝ) := slope u t x - slope (1-u) t (1-x)

/-- Numerator of the second variation on the open probability interval. -/
def bend (u t x : ℝ) := t*x^2 - (2*u+t-1)*x + u

/-- A stationary rate at a nonuniform spectrum with one large eigenvalue. -/
def Contact (u t x : ℝ) :=
  0 < t ∧ u < x ∧ x < 1 ∧ binarySlack u t x = 0 ∧ marginal u t x = 0

variable {u t x y a b : ℝ}

lemma binary_deriv (hu : 0 < u) (hv : u < 1) (t : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (binarySlack u t) (marginal u t x) x := by
  have h := (term_deriv (sub_pos.mpr hv) t (sub_pos.mpr hx.2)).comp x
    ((hasDerivAt_id' x).const_sub 1)
  convert (term_deriv hu t hx.1).add h using 1
  · rfl
  simp [marginal,sub_eq_add_neg]

lemma slope_deriv (hu : 0 < u) (t : ℝ) (hx : 0 < x) :
    HasDerivAt (slope u t) ((u-(t-1)*x)/x^2) x := by
  have hi := hasDerivAt_id' x
  have hl := (hi.div_const u).log (div_pos hx hu).ne'
  have hr := (((hi.inv hx.ne').const_mul u).const_sub 1).sub_const t
  have hd := (hl.const_mul (1-t)).add hr
  convert hd using 1
  · funext z
    simp [slope,div_eq_mul_inv]
  simp
  field_simp
  ring

lemma marginal_deriv (hu : 0 < u) (hv : u < 1) (t : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (marginal u t) (bend u t x / (x^2*(1-x)^2)) x := by
  have h := (slope_deriv (sub_pos.mpr hv) t (sub_pos.mpr hx.2)).comp x
    ((hasDerivAt_id' x).const_sub 1)
  convert (slope_deriv hu t hx.1).sub h using 1
  · rfl
  have ha := hx.1
  have hb := sub_pos.mpr hx.2
  unfold bend
  field_simp
  ring

/-! ## B. Separation -/

lemma slack_step (hu : 0 < u) (hv : u < 1) (t : ℝ) (ha : 0 < a) (hb : b < 1)
    (hab : a < b) : ∃ z ∈ Ioo a b,
      marginal u t z * (b-a) = binarySlack u t b - binarySlack u t a := by
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (binarySlack u t) (marginal u t) hab
    (fun _ h => (binary_deriv hu hv t (Icc_subset_Ioo ha hb h)).continuousAt.continuousWithinAt)
    (fun _ h => binary_deriv hu hv t (Icc_subset_Ioo ha hb (Ioo_subset_Icc_self h)))
  exact ⟨z,hz,(eq_div_iff (sub_pos.mpr hab).ne').mp he⟩

lemma marginal_step (hu : 0 < u) (hv : u < 1) (t : ℝ) (ha : 0 < a) (hb : b < 1)
    (hab : a < b) : ∃ z ∈ Ioo a b, ∃ w : ℝ, 0 < w ∧
      bend u t z * w = marginal u t b - marginal u t a := by
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (marginal u t)
    (fun z => bend u t z / (z^2*(1-z)^2)) hab
    (fun _ h => (marginal_deriv hu hv t (Icc_subset_Ioo ha hb h)).continuousAt.continuousWithinAt)
    (fun _ h => marginal_deriv hu hv t (Icc_subset_Ioo ha hb (Ioo_subset_Icc_self h)))
  have hp := ha.trans hz.1
  have hn := sub_pos.mpr (hz.2.trans hb)
  have hd := sub_pos.mpr hab
  refine ⟨z,hz,(b-a)/(z^2*(1-z)^2),by positivity,?_⟩
  rw [← (eq_div_iff hd.ne').mp he]
  ring

lemma no_alternation (hu : 0 < u) (hv : u < 1) (ht : 0 < t)
    {p q r : ℝ} (hp : u < p) (hq : p < q) (hr : q < r) (hr' : r < 1)
    (h₁ : marginal u t p ≤ marginal u t u) (h₂ : marginal u t p ≤ marginal u t q)
    (h₃ : marginal u t r ≤ marginal u t q) : False := by
  obtain ⟨i,hi,w,hw,ei⟩ := marginal_step hu hv t hu (hq.trans (hr.trans hr')) hp
  obtain ⟨j,hj,v,hv',ej⟩ := marginal_step hu hv t (hu.trans hp) (hr.trans hr') hq
  obtain ⟨k,hk,z,hz,ek⟩ := marginal_step hu hv t ((hu.trans hp).trans hq) hr' hr
  have a : bend u t i ≤ 0 := le_of_mul_le_mul_right (by linarith only [ei,h₁]) hw
  have b : 0 ≤ bend u t j := le_of_mul_le_mul_right (by linarith only [ej,h₂]) hv'
  have c : bend u t k ≤ 0 := le_of_mul_le_mul_right (by linarith only [ek,h₃]) hz
  have hij := sub_pos.mpr (hi.2.trans hj.1)
  have hjk := sub_pos.mpr (hj.2.trans hk.1)
  have hik := sub_pos.mpr ((hi.2.trans hj.1).trans (hj.2.trans hk.1))
  unfold bend at a b c
  linarith only [mul_nonpos_of_nonpos_of_nonneg a hjk.le,
    mul_nonpos_of_nonpos_of_nonneg c hij.le, mul_nonneg b hik.le,
    mul_pos (mul_pos ht hij) (mul_pos hjk hik)]

/-- Every nonuniform double zero is a strict global minimum above equilibrium. -/
lemma contact_positive (hu : 0 < u) (h : Contact u t x)
    (hy : u < y) (hy' : y < 1) (hne : y ≠ x) : 0 < binarySlack u t y := by
  obtain ⟨ht,hx,hx',he,hm⟩ := h
  have hv := hx.trans hx'
  have hs : binarySlack u t u = 0 := by simp [binarySlack,term,hu.ne',(sub_pos.mpr hv).ne']
  have hd : marginal u t u = 0 := by simp [marginal,slope,hu.ne',(sub_pos.mpr hv).ne']
  by_contra! hn
  rcases lt_or_gt_of_ne hne with hl|hl
  · obtain ⟨p,hp,ep⟩ := slack_step hu hv t hu hy' hy
    obtain ⟨q,hq,eq⟩ := slack_step hu hv t (hu.trans hy) hx' hl
    have a : marginal u t p ≤ 0 :=
      le_of_mul_le_mul_right (by linarith only [ep,hs,hn]) (sub_pos.mpr hy)
    have b : 0 ≤ marginal u t q :=
      le_of_mul_le_mul_right (by linarith only [eq,he,hn]) (sub_pos.mpr hl)
    exact no_alternation hu hv ht hp.1 (hp.2.trans hq.1) hq.2 hx'
      (by rw [hd]; exact a) (a.trans b) (by rw [hm]; exact b)
  obtain ⟨p,hp,ep⟩ := slack_step hu hv t hu hx' hx
  obtain ⟨r,hr,er⟩ := slack_step hu hv t (hu.trans hx) hy' hl
  have a : marginal u t p = 0 := (mul_eq_zero.mp
    (ep.trans (by rw [he,hs,sub_zero]))).resolve_right (sub_pos.mpr hx).ne'
  have b : marginal u t r ≤ 0 :=
    le_of_mul_le_mul_right (by linarith only [er,he,hn]) (sub_pos.mpr hl)
  exact no_alternation hu hv ht hp.1 hp.2 hr.1 (hr.2.trans hy') (by rw [a,hd])
    (by rw [a,hm]) (by rw [hm]; exact b)

/-- The entropy of a nonuniform two-level spectrum relative to equilibrium. -/
def binaryEntropy (u x : ℝ) := x*log (x/u) + (1-x)*log ((1-x)/(1-u))

lemma binaryEntropy_pos (hu : 0 < u) (hx : u < x) (hx' : x < 1) :
    0 < binaryEntropy u x := by
  have ha := hu.trans hx
  have hb := sub_pos.mpr hx'
  have hc := sub_pos.mpr (hx.trans hx')
  have h := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos hu ha)
    ((div_lt_one ha).mpr hx).ne) ha
  have k := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hc hb)) hb.le
  rw [log_div hu.ne' ha.ne',mul_sub,mul_sub,mul_div_cancel₀ _ ha.ne'] at h
  rw [log_div hc.ne' hb.ne',mul_sub,mul_sub,mul_div_cancel₀ _ hb.ne'] at k
  rw [binaryEntropy,log_div ha.ne' hu.ne',log_div hb.ne' hc.ne']
  linarith only [h,k]

lemma slack_change (u t s x : ℝ) :
    binarySlack u t x = binarySlack u s x + (s-t)*binaryEntropy u x := by
  unfold binarySlack term binaryEntropy
  ring

lemma contact_comparison {s : ℝ} (hu : 0 < u) (h : Contact u t x)
    (hy : u < y) (hy' : y < 1) (hne : y ≠ x) (he : binarySlack u s y = 0) :
    t < s ∧ binarySlack u s x < 0 := by
  have hp := contact_positive hu h hy hy' hne
  rw [slack_change u t s y,he,zero_add] at hp
  have ht := pos_of_mul_pos_left hp (binaryEntropy_pos hu hy hy').le
  refine ⟨sub_pos.mp ht,?_⟩
  have hx := h.2.2.2.1
  rw [slack_change u t s x] at hx
  linarith only [hx,mul_pos ht (binaryEntropy_pos hu h.2.1 h.2.2.1)]

/-- The double-zero equations select a unique pair of rate and large eigenvalue. -/
lemma contact_unique {s : ℝ} (hu : 0 < u) (h : Contact u t x) (k : Contact u s y) :
    t = s ∧ x = y := by
  by_cases hn : y = x
  · subst y
    have he := h.2.2.2.1
    rw [slack_change u t s x,k.2.2.2.1,zero_add] at he
    have hz := (mul_eq_zero.mp he).resolve_right (binaryEntropy_pos hu h.2.1 h.2.2.1).ne'
    exact ⟨(sub_eq_zero.mp hz).symm,rfl⟩
  exact False.elim ((contact_comparison hu h k.2.1 k.2.2.1 hn k.2.2.2.1).1.not_ge
    (contact_comparison hu k h.2.1 h.2.2.1 (Ne.symm hn) h.2.2.2.1).1.le)

/-- One marginal evaluation tells which side of the optimum contains a trial. -/
lemma marginal_sign {s : ℝ} (hu : 0 < u) (h : Contact u t x) (hy : u < y)
    (hy' : y < 1) (he : binarySlack u s y = 0) :
    (y < x → marginal u s y < 0) ∧ (x < y → 0 < marginal u s y) := by
  have hx := h.2.1
  have hx' := h.2.2.1
  have hv := hx.trans hx'
  have hs : binarySlack u s u = 0 := by simp [binarySlack,term,hu.ne',(sub_pos.mpr hv).ne']
  have hd : marginal u s u = 0 := by simp [marginal,slope,hu.ne',(sub_pos.mpr hv).ne']
  constructor
  · intro hl
    obtain ⟨ht,hf⟩ := contact_comparison hu h hy hy' hl.ne he
    obtain ⟨p,hp,ep⟩ := slack_step hu hv s hu hy' hy
    obtain ⟨q,hq,eq⟩ := slack_step hu hv s (hu.trans hy) hx' hl
    have a : marginal u s p = 0 := (mul_eq_zero.mp
      (ep.trans (by rw [he,hs,sub_zero]))).resolve_right (sub_pos.mpr hy).ne'
    have b : marginal u s q ≤ 0 :=
      le_of_mul_le_mul_right (by linarith only [eq,he,hf]) (sub_pos.mpr hl)
    by_contra! hn
    exact no_alternation hu hv (h.1.trans ht) hp.1 hp.2 hq.1 (hq.2.trans hx')
      (by rw [a,hd]) (by rw [a]; exact hn) (b.trans hn)
  intro hl
  obtain ⟨ht,hf⟩ := contact_comparison hu h hy hy' hl.ne' he
  obtain ⟨p,hp,ep⟩ := slack_step hu hv s hu hx' hx
  obtain ⟨q,hq,eq⟩ := slack_step hu hv s (hu.trans hx) hy' hl
  have a : marginal u s p ≤ 0 :=
    le_of_mul_le_mul_right (by linarith only [ep,hs,hf]) (sub_pos.mpr hx)
  have b : 0 ≤ marginal u s q :=
    le_of_mul_le_mul_right (by linarith only [eq,he,hf]) (sub_pos.mpr hl)
  by_contra! hn
  exact no_alternation hu hv (h.1.trans ht) hp.1 (hp.2.trans hq.1) hq.2 hy'
    (by rw [hd]; exact a) (a.trans b) (hn.trans b)

end QuantumRelaxation.UniformReset
