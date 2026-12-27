/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.CutAlgorithm
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.CutRows

/-!
# Sharp unequal-mass cuts for quantum entropy contraction
A test for when the binary optimum is the full quantum optimum.

## i. Overview
First variation forces lumpability without any mixing hypothesis. Conversely,
conditional resampling and total jump rates at least as fast as the binary
optimum suffice on a lumpable cut. These conditions allow self jumps.

## ii. Key results
* `pair_exact_iff` characterizes equality under the two rate floors.
* `certified_interval` transfers both rational endpoints to the quantum rate.

## iii. Table of contents
* A. Projection and lifting
* B. Equality and obstruction
* C. Rational certificates

## iv. References
Uses the results in CutAlgorithm and CutRows.
-/

@[expose] public section
noncomputable section
open Finset Real Filter Topology ReversibleFlow
namespace QuantumRelaxation.Cut

variable {ι : Type*} [Fintype ι] {q x z : ι → ℝ} {r : ι → ι → ℝ}
  {m g a : ℝ} {s : ι → Bool}

open UniformReset

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {u t y : ℝ}

/-! ## A. Projection and lifting -/

lemma block_positive (h : Network q r m g) (hs : ∑ i ∈ side s true, q i = u)
    (hu : 0 < u) (hv : u < 1) : ∀ b, 0 < blockMass q s b := by
  intro b
  unfold blockMass
  cases b
  · linarith only [h.norm,hs,hv,sides_add s q]
  exact hs.symm ▸ hu

lemma lift_pair (h : Network q r m g) (hs : ∑ i ∈ side s true, q i = u)
    (hu : 0 < u) (hv : u < 1) (hl : Lumpable r s) (hr : PairFloor q r s a)
    (hc : a ∈ cutRates q r s u) : PopulationBound q r a := by
  intro p hp hn
  have hb := block_positive h hs hu hv
  have hp' (b) : 0 < ∑ i ∈ side s b, p i := by
    obtain ⟨i,hi⟩ := block_site hb b
    exact sum_pos (fun i _ => hp i) ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩
  let w := ∑ i ∈ side s true, p i
  have hw : 0 < w := hp' true
  have hw' : w < 1 := by unfold w; linarith only [hp' false,sides_add s p,hn]
  let f := fun b : Bool => if b then w/u else (1-w)/(1-u)
  let v := fun i => p i/q i
  have hx (i) : 0 < v i := div_pos (hp i) (h.positive i)
  have hx' (i) : q i*v i = p i := mul_div_cancel₀ _ (h.positive i).ne'
  have hf (b) : 0 < f b := by
    unfold f
    split
    · exact div_pos hw hu
    exact div_pos (sub_pos.mpr hw') (sub_pos.mpr hv)
  have hm (b) : ∑ j ∈ side s b, q j*v j = blockMass q s b*f b := by
    have hz : ∑ i ∈ side s false, q i = 1-u := by linarith only [sides_add s q,hs,h.norm]
    simp only [hx',blockMass]
    cases b
    · simp only [f,Bool.false_eq_true,↓reduceIte,hz,mul_div_cancel₀ _ (sub_pos.mpr hv).ne']
      unfold w
      linarith only [sides_add s p,hn]
    simp [hs,f,mul_div_cancel₀ _ hu.ne',w]
  have he := pair_mixing h hl hr hb hx hf hm
  rw [block_gap h hm,directed_eq h,directed_eq h] at he
  simp only [hx'] at he
  have ht : a*classicalD q (fun i => q i*f (s i)) ≤
      classicalI q r (fun i => q i*f (s i)) := hc w hw hw'
  linarith only [he,ht]

lemma lift_cut (h : Network q r m g) (hs : ∑ i ∈ side s true, q i = u)
    (hu : 0 < u) (hv : u < 1) (hl : Lumpable r s) (hr : InternalFloor q r s a)
    (_ha : 0 ≤ a) (hc : a ∈ cutRates q r s u) : PopulationBound q r a :=
  lift_pair h hs hu hv hl (pair_of_internal h (block_positive h hs hu hv) hr) hc

lemma cut_downward (h : Network q r m g) (hs : ∑ i ∈ side s true, q i = u)
    (hu : 0 < u) (hv : u < 1) (ht : t ∈ cutRates q r s u) (ha : a ≤ t) :
    a ∈ cutRates q r s u := by
  intro w hw hw'
  refine le_trans (mul_le_mul_of_nonneg_right ha ?_) (ht w hw hw')
  let v := splitRatio s u w
  have hn : ∑ i, q i*v i = 1 := by simpa using split_sum h.norm hs hu hv w (fun _ => 1)
  have hp (i) : 0 < v i := by
    have := sub_pos.mpr hv
    have := sub_pos.mpr hw'
    unfold v splitRatio
    split <;> positivity
  have hh : 0 ≤ ∑ i, q i*edgeKL (v i) 1 :=
    sum_nonneg fun i _ => mul_nonneg (h.positive i).le (edge_nonnegative (hp _) one_pos)
  simp only [edgeKL,log_one,sub_zero,mul_add,mul_sub,mul_one,sum_add_distrib,
    sum_sub_distrib,hn,h.norm,sub_add_cancel] at hh
  rw [density_entropy h]
  exact hh

variable [Nontrivial ι] (e : OrthonormalBasis ι ℂ H)

/-- Lower certificate for any admissible binary coefficient. -/
lemma quantum_lower (h : Network q r m g) (hs : ∑ i ∈ side s true, q i = u)
    (hu : 0 < u) (hv : u < 1) (hl : Lumpable r s) (hr : InternalFloor q r s a)
    (hi : ∀ i, a ≤ outRate r i) (ha : 0 ≤ a) (hc : a ∈ cutRates q r s u) :
    a ≤ optimum e q r :=
  (sharp_constant e h.positive h.norm h.rates).2
    (lift_population e h (lift_cut h hs hu hv hl hr ha hc) hi)

/-- Any lower endpoint below the binary optimum can be checked directly. -/
lemma pair_lower (h : Network q r m g) (hs : ∑ i ∈ side s true, q i = u)
    (hu : 0 < u) (hv : u < 1) (hl : Lumpable r s) (hr : PairFloor q r s a)
    (hi : ∀ i, a ≤ outRate r i) (ht : t ∈ cutRates q r s u) (ha : a ≤ t) :
    a ≤ optimum e q r :=
  (sharp_constant e h.positive h.norm h.rates).2
    (lift_population e h (lift_pair h hs hu hv hl hr (cut_downward h hs hu hv ht ha)) hi)

/-! ## B. Equality and obstruction -/

lemma exact_implies_lumpable (h : Network q r m g) (hs : ∑ i ∈ side s true, q i = u)
    (hu : 0 < u) (hv : u < 1/2) (hc : Contact u t y)
    (he : optimum e q r = speed q r s u * t) : Lumpable r s := by
  have ha := diagonal_bound e h (sharp_constant e h.positive h.norm h.rates).1
  rw [he] at ha
  let f := fun b : Bool => if b then y/u else (1-y)/(1-u)
  have hp := hu.trans hc.2.1
  have hw := sub_pos.mpr (show u < 1 by linarith)
  have hz := sub_pos.mpr hc.2.2.1
  refine lumpable_of_touch h (s := s) f (by intro b; unfold f; split <;> positivity) ?_ ?_ ha ?_
  · exact ne_of_gt (show (1-y)/(1-u) < y/u from
      lt_trans ((div_lt_one hw).mpr (by linarith [hc.2.1])) ((one_lt_div hu).mpr hc.2.1))
  · simpa [splitRatio,f] using split_sum h.norm hs hu (by linarith) y (fun _ => 1)
  · change directed q r (splitRatio s u y) = _*classicalD q (fun i => q i*splitRatio s u y i)
    rw [directed_eq h,split_loss h s hu (by linarith),split_entropy h hs hu (by linarith),
      slack_change u 0 t y,hc.2.2.2.1,zero_add,sub_zero,mul_assoc]

lemma strict_of_not_lumpable (h : Network q r m g) (hs : ∑ i ∈ side s true, q i = u)
    (hu : 0 < u) (hv : u < 1/2) (hc : Contact u t y) (ht : t < 2) (hl : ¬ Lumpable r s) :
    optimum e q r < speed q r s u * t :=
  lt_of_le_of_ne (quantum_cut_bound e h hs hu hv hc ht)
    (fun he => hl (exact_implies_lumpable e h hs hu hv hc he))

/-- The rates of resampling inside and across a block can be added. -/
lemma pair_exact_iff (h : Network q r m g) (hs : ∑ i ∈ side s true, q i = u)
    (hu : 0 < u) (hv : u < 1/2) (hc : Contact u t y) (ht : t < 2)
    (hr : PairFloor q r s (speed q r s u * t)) (hi : ∀ i, speed q r s u * t ≤ outRate r i) :
    optimum e q r = speed q r s u * t ↔ Lumpable r s := by
  refine ⟨exact_implies_lumpable e h hs hu hv hc,fun hl =>
    le_antisymm (quantum_cut_bound e h hs hu hv hc ht)
      (pair_lower e h hs hu (by linarith) hl hr hi (cut_greatest h hs hu hv hc ht).1 le_rfl)⟩

lemma exact_iff_lumpable (h : Network q r m g) (hs : ∑ i ∈ side s true, q i = u)
    (hu : 0 < u) (hv : u < 1/2) (hc : Contact u t y) (ht : t < 2)
    (hr : InternalFloor q r s (speed q r s u * t)) (hi : ∀ i, speed q r s u * t ≤ outRate r i) :
    optimum e q r = speed q r s u * t ↔ Lumpable r s := by
  refine ⟨exact_implies_lumpable e h hs hu hv hc,fun hl =>
    le_antisymm (quantum_cut_bound e h hs hu hv hc ht)
      (quantum_lower e h hs hu (by linarith) hl hr hi ?_ (cut_greatest h hs hu hv hc ht).1)⟩
  exact mul_nonneg (div_nonneg (crossing_nonneg h s)
    (mul_nonneg (by positivity) (by linarith))) hc.1.le

/-! ## C. Rational certificates -/

/-- Checking the floors at the rational upper endpoint certifies the whole interval. -/
lemma certified_interval {U F ε : ℚ} (h : Network q r m g)
    (hs : ∑ i ∈ side s true, q i = (U:ℝ)) (hf : crossing q r s = (F:ℝ))
    (hu : 0 < U) (hv : 2*U < 1) (he : 0 < ε) (hl : Lumpable r s) :
    let p := cutInterval U F ε hu hv he
    InternalFloor q r s (p.2:ℝ) → (∀ i, (p.2:ℝ) ≤ outRate r i) →
    IsGreatest (cutRates q r s U) (optimum e q r) ∧
      (p.1:ℝ) ≤ optimum e q r ∧ optimum e q r ≤ (p.2:ℝ) ∧ p.2-p.1 < ε := by
  intro p hr hi
  have hp : (0:ℝ) < U := by exact_mod_cast hu
  have hh : (2:ℝ)*U < 1 := by exact_mod_cast hv
  have hv' : (U:ℝ) < 1/2 := by linarith
  obtain ⟨t,y,hc,_,ht⟩ := biased_contact hp hv'
  obtain ⟨a,hg,ha,hb,hw,_⟩ := cutInterval_spec e h hs hf hu hv he
  have eq := hg.unique (cut_greatest h hs hp hv' hc ht)
  subst a
  have hr' : InternalFloor q r s (speed q r s U * t) := by
    intro i j hij hsi
    exact le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hb (h.positive j).le)
      (block_positive h hs hp (by linarith) _).le) (hr i j hij hsi)
  rw [(exact_iff_lumpable e h hs hp hv' hc ht hr' (fun i => hb.trans (hi i))).mpr hl]
  exact ⟨hg,ha,hb,hw⟩

end QuantumRelaxation.Cut
