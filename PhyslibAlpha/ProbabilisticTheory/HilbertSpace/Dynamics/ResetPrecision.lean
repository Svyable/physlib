/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.ResetBracket

/-!
# Arbitrarily precise rational reset certificates
Strict tests at rational arguments enclose the optimal entropy decay rate.

## i. Overview
Continuity permits choosing two rational spectra on opposite sides of the
unique contact. A second perturbation replaces each quotient by a rational
auxiliary rate. All transcendental comparisons have strict margins.

## ii. Key results
* `RateCertificate.sound` bounds any contact rate.
* `reset_precision` supplies a finite certificate at every positive tolerance.

## iii. Table of contents
* A. Strict tests
* B. Density

## iv. References
Uses the marginal sign theorem in ResetContact and the bounds in ResetBracket.
-/

@[expose] public section
open Real Filter Topology Set
namespace QuantumRelaxation.UniformReset

/-! ## A. Strict tests -/

/-- A two-spectrum rational certificate with auxiliary rates at both probes. -/
structure RateCertificate (u : ℝ) (a b l r c d : ℚ) : Prop where
  left_mem : (a:ℝ) ∈ Ioo u 1
  right_mem : (b:ℝ) ∈ Ioo u 1
  left_slack : 0 < binarySlack u l a
  left_sign : marginal u l a < 0
  right_slack : binarySlack u r b < 0
  right_sign : 0 < marginal u r b
  above_one : 1 < (c:ℝ)
  lower : ((c:ℝ)-1)*(log (b/u)-log ((1-(b:ℝ))/(1-u)))*((b:ℝ)*(1-(a:ℝ))) < (a:ℝ)-u
  upper : binarySlack u d b < 0

variable {u t x y c d : ℝ}

lemma RateCertificate.sound {a b l r c d : ℚ} (h : RateCertificate u a b l r c d)
    (hu : 0 < u) (hx : Contact u t x) : (c:ℝ) < t ∧ t < (d:ℝ) := by
  have ha := bracket_left hu hx h.left_mem.1 h.left_mem.2 h.left_slack.le h.left_sign.le
  have hb := bracket_right hu hx h.right_mem.1 h.right_mem.2 h.right_slack.le h.right_sign.le
  exact ⟨bracket_rate hu hx ha hb h.right_mem.2 h.above_one h.lower,
    trial_upper hu hx h.right_mem.1 h.right_mem.2 h.upper⟩

/-! ## B. Density -/

lemma rationals_near {P : ℝ → Prop} (h : ∀ᶠ z in 𝓝 x, P z) :
    (∃ a : ℚ, (a:ℝ) < x ∧ P a) ∧ (∃ b : ℚ, x < (b:ℝ) ∧ P b) := by
  obtain ⟨p,q,⟨hp,hq⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn hp
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn hq
  exact ⟨⟨a,ha',hs ⟨ha,ha'.trans hq⟩⟩,⟨b,hb,hs ⟨hp.trans hb,hb'⟩⟩⟩

lemma left_auxiliary (hu : 0 < u) (h : Contact u t x) (hy : u < y) (hl : y < x) :
    ∃ l : ℚ, 0 < binarySlack u l y ∧ marginal u l y < 0 := by
  have hy' := hl.trans h.2.2.1
  have hz := trial_zero hu hy hy'
  have hm := (marginal_sign hu h hy hy' hz).1 hl
  have hc : ContinuousAt (fun z => marginal u z y) (trialRate u y) := by
    unfold marginal slope
    fun_prop
  obtain ⟨l,hl',hs⟩ := (rationals_near (hc.eventually_lt continuousAt_const hm)).1
  refine ⟨l,?_,hs⟩
  rw [slack_change u l (trialRate u y),hz,zero_add]
  exact mul_pos (sub_pos.mpr hl') (binaryEntropy_pos hu hy hy')

lemma right_auxiliary (hu : 0 < u) (h : Contact u t x) (hy : x < y) (hr : y < 1) :
    ∃ r : ℚ, binarySlack u r y < 0 ∧ 0 < marginal u r y := by
  have hy' := h.2.1.trans hy
  have hz := trial_zero hu hy' hr
  have hm := (marginal_sign hu h hy' hr hz).2 hy
  have hc : ContinuousAt (fun z => marginal u z y) (trialRate u y) := by
    unfold marginal slope
    fun_prop
  obtain ⟨r,hr',hs⟩ := (rationals_near (continuousAt_const.eventually_lt hc hm)).2
  refine ⟨r,?_,hs⟩
  rw [slack_change u r (trialRate u y),hz,zero_add]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hr') (binaryEntropy_pos hu hy' hr)

lemma strict_floor (hu : 0 < u) (h : Contact u t x) (hc : c < t) :
    (c-1)*(log (x/u)-log ((1-x)/(1-u)))*(x*(1-x)) < x-u := by
  have hx := h.2.1
  have hx' := h.2.2.1
  have hp := hu.trans hx
  have hv := sub_pos.mpr (hx.trans hx')
  have hw := sub_pos.mpr hx'
  have ha := log_pos ((one_lt_div hu).mpr hx)
  have hb := log_neg (div_pos hw hv) ((div_lt_one hv).mpr (by linarith))
  have hi : (1-u)/(1-x)-u/x = (x-u)/(x*(1-x)) := by field_simp; ring
  have hm := h.2.2.2.2
  unfold marginal slope at hm
  rw [← lt_div_iff₀ (mul_pos hp hw),← hi]
  linarith only [hm,mul_pos (sub_pos.mpr hc) (sub_pos.mpr (hb.trans ha))]

lemma nearby_probes (hu : 0 < u) (h : Contact u t x) (hc : c < t) (hd : t < d) :
    ∃ a b : ℚ, (a:ℝ) ∈ Ioo u x ∧ (b:ℝ) ∈ Ioo x 1 ∧
      (c-1)*(log (b/u)-log ((1-(b:ℝ))/(1-u)))*((b:ℝ)*(1-(a:ℝ))) < (a:ℝ)-u ∧
      binarySlack u d b < 0 := by
  have hx := h.2.1
  have hx' := h.2.2.1
  have hp := hu.trans hx
  have hv := hx.trans hx'
  have hs : binarySlack u d x < 0 := by
    rw [slack_change u d t,h.2.2.2.1,zero_add]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hd) (binaryEntropy_pos hu hx hx')
  have he : ∀ᶠ z in 𝓝 x, (c-1)*(log (x/u)-log ((1-x)/(1-u)))*(x*(1-z)) < z-u :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (strict_floor hu h hc)
  obtain ⟨a,ha,ha',hf⟩ := (rationals_near
    ((show ∀ᶠ z in 𝓝 x, u < z from lt_mem_nhds hx).and he)).1
  have hl : ContinuousAt (fun z => (c-1)*(log (z/u)-log ((1-z)/(1-u)))*(z*(1-(a:ℝ)))) x := by
    have h1 := (div_pos hp hu).ne'
    have h2 := (div_pos (sub_pos.mpr hx') (sub_pos.mpr hv)).ne'
    fun_prop (disch := assumption)
  have hb := (binary_deriv hu hv d ⟨hp,hx'⟩).continuousAt
  obtain ⟨b,hb',hb'',hg,hk⟩ := (rationals_near
    ((show ∀ᶠ z in 𝓝 x, z < 1 from gt_mem_nhds hx').and
      ((hl.eventually_lt continuousAt_const hf).and (hb.eventually_lt continuousAt_const hs)))).2
  exact ⟨a,b,⟨ha',ha⟩,⟨hb',hb''⟩,hg,hk⟩

lemma reset_precision {ι H : Type*} [Fintype ι] [Nontrivial ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (e : OrthonormalBasis ι ℂ H)
    (hu : 0 < u) (hn : ∑ _i : ι, u = 1) (hd : 2 < Fintype.card ι)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a b l r c d : ℚ, RateCertificate u a b l r c d ∧ (d:ℝ)-c < ε ∧
      (c:ℝ) < optimum e (fun _ => u) (refresh fun _ => u) ∧
      optimum e (fun _ => u) (refresh fun _ => u) < (d:ℝ) := by
  let T := optimum e (fun _ => u) (refresh fun _ => u)
  obtain ⟨z,hz,_⟩ := optimal_contact e hu hn hd
  have ht : 1 < T := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity))
    (reset_floor_sqrt e hu hn hd)
  obtain ⟨c,hc,hc'⟩ := exists_rat_btwn (show max 1 (T-ε) < T by
    exact max_lt ht (sub_lt_self _ hε))
  obtain ⟨hc₁,hc₂⟩ := max_lt_iff.mp hc
  obtain ⟨d,hd',hd''⟩ := exists_rat_btwn (show T < (c:ℝ)+ε by linarith only [hc₂])
  obtain ⟨a,b,ha,hb,hf,hg⟩ := nearby_probes hu hz hc' hd'
  obtain ⟨l,hl,hl'⟩ := left_auxiliary hu hz ha.1 ha.2
  obtain ⟨r,hr,hr'⟩ := right_auxiliary hu hz hb.1 hb.2
  exact ⟨a,b,l,r,c,d,⟨⟨ha.1,ha.2.trans hz.2.2.1⟩,⟨hz.2.1.trans hb.1,hb.2⟩,
    hl,hl',hr,hr',hc₁,hf,hg⟩,by linarith only [hd''],hc',hd'⟩

end QuantumRelaxation.UniformReset
