/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.CutReset

/-!
# Rare sites in conditional reset networks
A third site tests the uniformity of a binary rate.

## i. Overview
Split the heavy block of a qutrit and assign half of a trial population to
its rare site. The binary coefficient for this competing cut approaches one,
while its speed is bounded above by the total jump intensity.

## ii. Key results
* `rare_slack` provides an explicit mass with negative binary slack.
* `rare_below` rules out any uniform bound above the total intensity.

## iii. Table of contents
* A. Scalar witness
* B. Three-site construction

## iv. References
Uses the results in CutReset.
-/

@[expose] public section
noncomputable section
open Finset Real ReversibleFlow
namespace QuantumRelaxation.Cut
open UniformReset

variable {u v d t y a : ℝ}

/-! ## A. Scalar witness -/

/-- Rare equilibrium weight for testing a proposed rate above one. -/
def rareWeight (a : ℝ) := (1/2) / exp ((1+a)/(a-1)+1)

lemma rare_range (ha : 1 < a) : 0 < rareWeight a ∧ rareWeight a < 1/2 := by
  have hp : 1 < exp ((1+a)/(a-1)+1) := by
    have hpos := div_pos (by linarith : 0 < 1+a) (sub_pos.mpr ha)
    simpa only [exp_zero] using exp_lt_exp.mpr (add_pos hpos one_pos)
  exact ⟨by unfold rareWeight; positivity,div_lt_self (by norm_num) hp⟩

lemma rare_slack (ha : 1 < a) : binarySlack (rareWeight a) a (1/2) < 0 := by
  let v := rareWeight a
  obtain ⟨hv,hv'⟩ := rare_range ha
  have hl : log ((1/2)/v) = (1+a)/(a-1)+1 := by
    unfold v rareWeight
    rw [div_div_cancel₀ (by norm_num : (1:ℝ)/2 ≠ 0),log_exp]
  have hk : -1 ≤ log ((1-1/2)/(1-v)) := by
    have hp : 0 < 1-v := by unfold v; linarith
    have ht := log_le_sub_one_of_pos (div_pos hp (by norm_num : (0:ℝ) < 1-1/2))
    rw [log_div hp.ne' (by norm_num)] at ht
    rw [log_div (by norm_num) hp.ne']
    rw [show (1-v)/(1-1/2) = 2*(1-v) by ring] at ht
    change 0 < v at hv
    linarith
  have hp : 0 < log ((1/2)/v) := log_pos ((one_lt_div hv).mpr hv')
  have hm : (a-1)*log ((1/2)/v) = 1+a+(a-1) := by
    rw [hl,mul_add,mul_div_cancel₀ _ (sub_pos.mpr ha).ne',mul_one]
  have hn : 1-1/2-(1-v)-a*(1-1/2) < 0 := by unfold v; linarith
  change term v a (1/2) + term (1-v) a (1-1/2) < 0
  unfold term
  change 0 < v at hv
  linarith only [hm,ha,hv,mul_pos hv hp,mul_le_mul_of_nonpos_left hk hn.le]

lemma contact_gt_one (hu : 0 < u) (hc : Contact u t y) : 1 < t := by
  have hp := hu.trans hc.2.1
  have hv := sub_pos.mpr (hc.2.1.trans hc.2.2.1)
  have hw := sub_pos.mpr hc.2.2.1
  have aux (b c : ℝ) (hb : 0 < b) (hc : 0 < c) (hne : c ≠ b) : b-c < term b 1 c := by
    have hh := mul_lt_mul_of_pos_left
      (log_lt_sub_one_of_pos (div_pos hc hb)
        (fun he => hne (by simpa using (div_eq_iff hb.ne').mp he))) hb
    rw [mul_sub,mul_div_cancel₀ _ hb.ne'] at hh
    unfold term
    linarith
  have hl : 0 < binarySlack u 1 y := by
    unfold binarySlack
    linarith only [aux _ _ hu hp hc.2.1.ne',aux _ _ hv hw (by linarith [hc.2.1])]
  rw [slack_change u 1 t y,hc.2.2.2.1,zero_add] at hl
  exact sub_pos.mp (pos_of_mul_pos_left hl (binaryEntropy_pos hu hc.2.1 hc.2.2.1).le)

/-! ## B. Three-site construction -/

/-- The designated light block contains only site zero. -/
def light (i : Fin 3) := decide (i = 0)

/-- The competing cut isolates site one. -/
def rare (i : Fin 3) := decide (i = 1)

/-- Refine the heavy block into masses v and 1-u-v. -/
def threeWeights (u v : ℝ) : Fin 3 → ℝ := ![u,v,1-u-v]

lemma three_data (hu : 0 < u) (hv : 0 < v) (hv' : v < 1-u) :
    (∀ i, 0 < threeWeights u v i) ∧ ∑ i, threeWeights u v i = 1 ∧
    ∑ i ∈ side light true, threeWeights u v i = u ∧
    ∑ i ∈ side rare true, threeWeights u v i = v := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [threeWeights] <;> linarith
  · simp [Fin.sum_univ_succ,threeWeights]
  · norm_num [side,sum_filter,Fin.sum_univ_succ,light,threeWeights]
  · norm_num [side,sum_filter,Fin.sum_univ_succ,rare,threeWeights]

lemma rare_speed (hu : 0 < u) (hu' : u < 1/2) (hv : 0 < v) (hv' : v < 1/2) (hd : 0 ≤ d) :
    speed (threeWeights u v) (localReset (threeWeights u v) light d) rare v ≤ 1+d := by
  have hp : 0 < 1-u := by linarith
  have hw : 0 < 1-v := by linarith
  rw [speed,div_le_iff₀ (by positivity)]
  norm_num [crossing,Fin.sum_univ_succ,rare,localReset,light,threeWeights,blockMass,
    side,sum_filter]
  field_simp
  nlinarith [mul_nonneg (mul_nonneg hd hu.le) (sq_nonneg v)]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (e : OrthonormalBasis (Fin 3) ℂ H)

/-- The competing singleton cut beats any proposed rate above total intensity. -/
lemma rare_below (hu : 0 < u) (hu' : u < 1/2) (hd : 0 ≤ d) (ha : 1+d < a) :
    let v := rareWeight (a/(1+d))
    let q := threeWeights u v
    optimum e q (localReset q light d) < a := by
  intro v q
  have hd' : 0 < 1+d := by linarith
  have hratio := (one_lt_div hd').mpr ha
  obtain ⟨hv,hv'⟩ := rare_range hratio
  obtain ⟨hq,hn,hs,hr⟩ := three_data hu hv (hv'.trans (by linarith))
  obtain ⟨i,_,hi⟩ := exists_min_image univ q univ_nonempty
  have hf (j) : q i ≤ q j := hi j (mem_univ j)
  have hb := block_positive (reset_network (hq i) hf hn) hs hu (by linarith)
  have h := local_network (hq i) hf hn hb hd
  obtain ⟨b,x,hc,_,ht⟩ := biased_contact hv hv'
  have hl := binary_global hv hv' hc ht (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have hk := rare_slack hratio
  rw [slack_change _ _ b] at hk
  have hlt : b < a/(1+d) := by
    by_contra! he
    exact hk.not_ge (add_nonneg hl (mul_nonneg (sub_nonneg.mpr he)
      (binaryEntropy_pos hv hv' (by norm_num)).le))
  refine lt_of_le_of_lt (quantum_cut_bound e h hr hv hv' hc ht) ?_
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (rare_speed hu hu' hv hv' hd) hc.1.le)
    (by rw [mul_comm]; exact (lt_div_iff₀ hd').mp hlt)

end QuantumRelaxation.Cut
