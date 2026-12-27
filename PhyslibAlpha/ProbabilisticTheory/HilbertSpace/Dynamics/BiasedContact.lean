/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.ResetAlgorithm

/-!
# The binary reset optimum at unequal masses
Every lighter side admits a unique interior minimizing bias.

## i. Overview
The trial rate returns to two at the reflected mass. Its positive
variation there yields a better trial. Positive curvature near equilibrium
then permits compact minimization away from the singular endpoint.

## ii. Key results
* `biased_contact` constructs a stationary minimizer for any real light mass.
* `biased_searchable` supplies termination for rational cut masses.

## iii. Table of contents
* A. Endpoint separation
* B. Interior minimization

## iv. References
Uses ResetFloor for the strict logarithm inequality and ResetContact
for the binary first and second variations.
-/

@[expose] public section
open Real Filter Topology Set
namespace QuantumRelaxation.UniformReset

/-! ## A. Endpoint separation -/

variable {u t x : ℝ}

lemma slack_at_base (hu : 0 < u) (hv : u < 1) (t : ℝ) :
    binarySlack u t u = 0 ∧ marginal u t u = 0 := by
  simp [binarySlack,term,marginal,slope,hu.ne',(sub_pos.mpr hv).ne']

lemma slack_at_reflection (hu : 0 < u) (hv : u < 1/2) :
    binarySlack u 2 (1-u) = 0 ∧ 0 < marginal u 2 (1-u) := by
  have hq := log_secant ((one_lt_div hu).mpr (show u < 1-u by linarith))
  have hl : log (u/(1-u)) = -log ((1-u)/u) := by rw [← log_inv,inv_div]
  rw [one_div,inv_div] at hq
  simp only [binarySlack,term,marginal,slope,sub_sub_cancel,hl]
  exact ⟨by ring,by linarith only [hq]⟩

lemma below_reflection (hu : 0 < u) (hv : u < 1/2) :
    ∃ y ∈ Ioo u (1-u), trialRate u y < 2 := by
  have hp : 0 < 1-u := by linarith
  have hh : 1-u < 1 := by linarith
  have hv' : u < 1 := by linarith
  obtain ⟨hf,hm⟩ := slack_at_reflection hu hv
  have hc := (marginal_deriv hu hv' 2 ⟨hp,hh⟩).continuousAt
  have he := continuousAt_const.eventually_lt hc hm
  obtain ⟨a,b,⟨ha,hb⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp he
  obtain ⟨y,hy,hy'⟩ := exists_between (max_lt ha (show u < 1-u by linarith))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hy
  obtain ⟨z,hz,hd⟩ := slack_step hu hv' 2 (hu.trans h₂) hh hy'
  have hz' : 0 < marginal u 2 z := hs ⟨h₁.trans hz.1,hz.2.trans hb⟩
  have hn := mul_pos hz' (sub_pos.mpr hy')
  rw [hd,hf,slack_change u 2 (trialRate u y) y,trial_zero hu h₂ (hy'.trans hh),zero_add,
    zero_sub,neg_pos] at hn
  exact ⟨y,⟨h₂,hy'⟩,sub_neg.mp
    (neg_of_mul_neg_left hn (binaryEntropy_pos hu h₂ (hy'.trans hh)).le)⟩

lemma above_near_base (hu : 0 < u) (hv : u < 1) (ht : t < 2) {y : ℝ} (hy : u < y) :
    ∃ a ∈ Ioo u y, a < 1 ∧ t < trialRate u a := by
  have hp : 0 < bend u t u := by
    unfold bend
    linarith only [mul_pos (mul_pos hu (sub_pos.mpr hv)) (sub_pos.mpr ht)]
  have hc : ContinuousAt (bend u t) u := by unfold bend; fun_prop
  obtain ⟨l,r,⟨hl,hr⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (continuousAt_const.eventually_lt hc hp)
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min hy (lt_min hr hv))
  obtain ⟨hay,hmin⟩ := lt_min_iff.mp ha'
  obtain ⟨har,ha1⟩ := lt_min_iff.mp hmin
  obtain ⟨z,hz,hd⟩ := slack_step hu hv t hu ha1 ha
  obtain ⟨p,hp',w,hw,he⟩ := marginal_step hu hv t hu (hz.2.trans ha1) hz.1
  have hk : 0 < bend u t p := hs ⟨hl.trans hp'.1,hp'.2.trans (hz.2.trans har)⟩
  have hm := mul_pos hk hw
  rw [he,(slack_at_base hu hv t).2,sub_zero] at hm
  have hn := mul_pos hm (sub_pos.mpr ha)
  rw [hd,(slack_at_base hu hv t).1,sub_zero,slack_change u t (trialRate u a) a,
    trial_zero hu ha ha1,zero_add] at hn
  exact ⟨a,⟨ha,hay⟩,ha1,sub_pos.mp (pos_of_mul_pos_left hn (binaryEntropy_pos hu ha ha1).le)⟩

/-! ## B. Interior minimization -/

lemma trial_positive (hu : 0 < u) (hx : u < x) (hx' : x < 1) : 0 < trialRate u x := by
  have hv := sub_pos.mpr (hx.trans hx')
  have hp := log_pos ((one_lt_div hu).mpr hx)
  have hn := log_neg (div_pos (sub_pos.mpr hx') hv) ((div_lt_one hv).mpr (by linarith))
  apply div_pos _ (binaryEntropy_pos hu hx hx')
  unfold binarySlack term
  linarith only [mul_pos (sub_pos.mpr hx) (sub_pos.mpr (hn.trans hp))]

lemma continuous_trial (hu : 0 < u) (hx : u < x) (hx' : x < 1) :
    ContinuousAt (trialRate u) x := by
  have hv := hx.trans hx'
  have hl := (div_pos (hu.trans hx) hu).ne'
  have hr := (div_pos (sub_pos.mpr hx') (sub_pos.mpr hv)).ne'
  apply ((binary_deriv hu hv 0 ⟨hu.trans hx,hx'⟩).continuousAt).div _
    (binaryEntropy_pos hu hx hx').ne'
  unfold binaryEntropy
  fun_prop (disch := assumption)

lemma reflection_rate (hu : 0 < u) (hv : u < 1/2) : trialRate u (1-u) = 2 := by
  have hl : u < 1-u := by linarith
  have hr : 1-u < 1 := by linarith
  have h := (slack_at_reflection hu hv).1
  rw [slack_change u 2 (trialRate u (1-u)) _,trial_zero hu hl hr,zero_add] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (binaryEntropy_pos hu hl hr).ne')

/-- Every lighter mass has a contact strictly before its reflection.
The minimizing rate is strictly below two. -/
lemma biased_contact (hu : 0 < u) (hv : u < 1/2) :
    ∃ t x, Contact u t x ∧ x < 1-u ∧ t < 2 := by
  have hv' : u < 1 := by linarith
  have hh : 1-u < 1 := by linarith
  obtain ⟨y,⟨hy,hy'⟩,ht⟩ := below_reflection hu hv
  obtain ⟨a,⟨ha,ha'⟩,_,hs⟩ := above_near_base hu hv' ht hy
  have hc : ContinuousOn (trialRate u) (Icc a (1-u)) :=
    fun _ hz => (continuous_trial hu (ha.trans_le hz.1) (hz.2.trans_lt hh)).continuousWithinAt
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨y,ha'.le,hy'.le⟩ hc
  have hle := hmin (show y ∈ Icc a (1-u) from ⟨ha'.le,hy'.le⟩)
  have hl : a < x := lt_of_le_of_ne hx.1 (by
    intro he
    rw [he] at hs
    exact hs.not_ge hle)
  have hr : x < 1-u := lt_of_le_of_ne hx.2 (by
    intro he
    rw [he,reflection_rate hu hv] at hle
    exact ht.not_ge hle)
  have hp := ha.trans hl
  have hq := hr.trans hh
  have hm : IsLocalMin (binarySlack u (trialRate u x)) x := by
    filter_upwards [Ioo_mem_nhds hl hr] with z hz
    have hz₁ := ha.trans hz.1
    have hz₂ := hz.2.trans hh
    change binarySlack u _ x ≤ binarySlack u _ z
    rw [trial_zero hu hp hq,slack_change u _ (trialRate u z) z,trial_zero hu hz₁ hz₂,zero_add]
    exact mul_nonneg (sub_nonneg.mpr (hmin (Ioo_subset_Icc_self hz)))
      (binaryEntropy_pos hu hz₁ hz₂).le
  exact ⟨_,x,⟨trial_positive hu hp hq,hp,hq,trial_zero hu hp hq,
    hm.hasDerivAt_eq_zero (binary_deriv hu hv' _ ⟨hu.trans hp,hq⟩)⟩,hr,hle.trans_lt ht⟩

lemma biased_searchable {q : ℚ} (hu : 0 < q) (hv : 2*q < 1) : Searchable q := by
  have hh : (2:ℝ)*q < 1 := by exact_mod_cast hv
  obtain ⟨t,z,h,_,_⟩ := biased_contact (u := (q:ℝ)) (by exact_mod_cast hu) (by linarith)
  exact ⟨hu,by linarith,t,z,h⟩


/-- Moving mass away from the lighter side costs strictly more than rate two. -/
lemma opposite_bias (hu : 0 < u) (hv : u < 1/2) (hx : 0 < x) (hl : x < u) :
    0 < binarySlack u 2 x := by
  have hh : u < 1 := by linarith
  obtain ⟨z,hz,he⟩ := slack_step hu hh 2 hx hh hl
  obtain ⟨p,hp,w,hw,hm⟩ := marginal_step hu hh 2 (hx.trans hz.1) hh hz.2
  have hk : 0 < bend u 2 p := by
    unfold bend
    linarith only [mul_pos (sub_pos.mpr hp.2) (show 0 < 1-2*p by linarith [hp.2])]
  have hn := mul_pos hk hw
  rw [hm,(slack_at_base hu hh 2).2,zero_sub,neg_pos] at hn
  have hg := mul_neg_of_neg_of_pos hn (sub_pos.mpr hl)
  rw [he,(slack_at_base hu hh 2).1,zero_sub] at hg
  linarith only [hg]

/-- A contact is optimal over both directions of the binary tilt. -/
lemma binary_global (hu : 0 < u) (hv : u < 1/2) (h : Contact u t x)
    (ht : t < 2) {y : ℝ} (hy : 0 < y) (hz : y < 1) : 0 ≤ binarySlack u t y := by
  rcases lt_trichotomy y u with hl|hl|hl
  · have hp := binaryEntropy_pos (show 0 < 1-u by linarith)
      (show 1-u < 1-y by linarith) (show 1-y < 1 by linarith)
    simp only [binaryEntropy,sub_sub_cancel] at hp
    rw [slack_change u t 2 y]
    exact add_nonneg (opposite_bias hu hv hy hl).le
      (mul_nonneg (sub_pos.mpr ht).le (by unfold binaryEntropy; linarith only [hp]))
  · rw [hl,(slack_at_base hu (by linarith) t).1]
  by_cases he : y = x
  · rw [he,h.2.2.2.1]
  exact (contact_positive hu h hl hz he).le

end QuantumRelaxation.UniformReset
