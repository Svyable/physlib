/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.CutSharpness

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.EntropyObstruction

/-!
# Exact quantum rate for reset with conditional resampling
The global reset supplies part of the local mixing required by a biased cut.

## i. Overview
Resample from equilibrium at unit rate and from the current block at rate d.
For binary optimum t, taking d at least t minus one attains t in every dimension.
At equality the previous internal floor fails on every nonsingleton block.

## ii. Key results
* `reset_sharp` proves the quantum rate for this family.
* `boundary_reset` exhibits strict improvement over the internal certificate.

## iii. Table of contents
* A. Reset network
* B. Sharpness

## iv. References
Uses the reset Dirichlet form of EntropyObstruction and the pair test of CutSharpness.
-/

@[expose] public section
noncomputable section
open Finset Real ReversibleFlow
namespace QuantumRelaxation.Cut
open UniformReset

variable {ι : Type*} [Fintype ι] {q : ι → ℝ} {s : ι → Bool} {m u d t y : ℝ}

/-! ## A. Reset network -/

/-- Global resampling at rate one plus block resampling at rate d. -/
def localReset (q : ι → ℝ) (s : ι → Bool) (d : ℝ) (i j : ι) :=
  q j + if s j = s i then d / blockMass q s (s i) * q j else 0

lemma reset_total (hn : ∑ i, q i = 1) (hb : ∀ b, 0 < blockMass q s b) (d : ℝ) (i : ι) :
    outRate (localReset q s d) i = 1+d := by
  simp only [outRate,localReset,sum_add_distrib,hn,← sum_filter,← mul_sum]
  exact congrArg (1 + ·) (div_mul_cancel₀ d (hb (s i)).ne')

lemma local_network (hm : 0 < m) (hq : ∀ i, m ≤ q i) (hn : ∑ i, q i = 1)
    (hb : ∀ b, 0 < blockMass q s b) (hd : 0 ≤ d) : Network q (localReset q s d) m 1 := by
  have hp (i) := hm.trans_le (hq i)
  have hr (i j) : q j ≤ localReset q s d i j := by
    unfold localReset
    apply le_add_of_nonneg_right
    split
    · exact mul_nonneg (div_nonneg hd (hb _).le) (hp j).le
    exact le_rfl
  refine ⟨hm,one_pos,hq,hn,fun i j => (hp j).le.trans (hr i j),?_,?_,?_⟩
  · intro i j
    by_cases he : s i = s j
    · simp only [localReset,he,↓reduceIte]
      ring
    simp [localReset,he,Ne.symm he,mul_comm]
  · intro x hx
    rw [one_mul,← reset_form hn x hx]
    unfold production
    refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_) (by norm_num)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hr i j) (hp i).le)
      (mul_self_nonneg _)
  intro i
  exact hn.ge.trans (sum_le_sum fun j _ => hr i j)

lemma local_exit (q : ι → ℝ) (s : ι → Bool) (d : ℝ) (i : ι) :
    exitToOther (localReset q s d) s i = blockMass q s (!s i) := by
  rw [exitToOther,blockMass,side,sum_filter]
  refine sum_congr rfl fun j _ => ?_
  cases hi : s i <;> cases hj : s j <;> simp [localReset,hi,hj]

lemma local_speed (hn : ∑ i, q i = 1) (hs : ∑ i ∈ side s true, q i = u)
    (hu : 0 < u) (hv : u < 1) (d : ℝ) : speed q (localReset q s d) s u = 1 := by
  have hz : blockMass q s false = 1-u := by
    unfold blockMass
    linarith only [sides_add s q,hs,hn]
  have aux (b) : (∑ i ∈ side s b, ∑ j, if s i = s j then 0 else q i*localReset q s d i j) =
      blockMass q s b * blockMass q s (!b) := by
    rw [blockMass,sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [← on_side b hi,← local_exit q s d i,exitToOther,mul_sum]
    exact sum_congr rfl fun j _ => by split <;> simp
  rw [speed,crossing,← sides_add s,aux,aux]
  simp only [Bool.not_true,Bool.not_false,hz,show blockMass q s true = u from hs]
  have := sub_pos.mpr hv
  field_simp
  ring

lemma local_pairs (hq : ∀ i, 0 < q i) (hn : ∑ i, q i = 1)
    (hb : ∀ b, 0 < blockMass q s b) (hd : t ≤ 1+d) :
    PairFloor q (localReset q s d) s t := by
  intro i j k _ _ hj hk
  have he : blockMass q s true + blockMass q s false = 1 := (sides_add s q).trans hn
  have aux (l) : localReset q s d i l / q l =
      1 + if s l = s i then d / blockMass q s (s i) else 0 := by
    unfold localReset
    split <;> simp [add_div,(hq l).ne']
  rw [aux,aux,hj,hk]
  cases hsi : s i <;>
    simp [mul_add,mul_div_cancel₀ _ (hb _).ne'] <;> linarith

/-! ## B. Sharpness -/

lemma contact_ge_one (hu : 0 < u) (hc : Contact u t y) : 1 ≤ t := by
  have hp := hu.trans hc.2.1
  have hv := sub_pos.mpr (hc.2.1.trans hc.2.2.1)
  have hw := sub_pos.mpr hc.2.2.1
  have hl : 0 ≤ binarySlack u 1 y := by
    have ht (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a-b ≤ term a 1 b := by
      have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hb ha)) ha.le
      rw [mul_sub,mul_div_cancel₀ _ ha.ne'] at hh
      unfold term
      linarith
    unfold binarySlack
    linarith only [ht _ _ hu hp,ht _ _ hv hw]
  rw [slack_change u 1 t y,hc.2.2.2.1,zero_add] at hl
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hl (binaryEntropy_pos hu hc.2.1 hc.2.2.1))

variable [Nontrivial ι] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (e : OrthonormalBasis ι ℂ H)

lemma reset_sharp (hm : 0 < m) (hq : ∀ i, m ≤ q i) (hn : ∑ i, q i = 1)
    (hs : ∑ i ∈ side s true, q i = u) (hu : 0 < u) (hv : u < 1/2)
    (hc : Contact u t y) (ht : t < 2) (hd : t ≤ 1+d) :
    optimum e q (localReset q s d) = t := by
  have hb := block_positive (reset_network hm hq hn) hs hu (by linarith)
  have h := local_network hm hq hn hb (show 0 ≤ d by linarith [contact_ge_one hu hc])
  have he := pair_exact_iff e h hs hu hv hc ht
  rw [local_speed hn hs hu (by linarith),one_mul] at he
  apply (he (local_pairs (fun i => hm.trans_le (hq i)) hn hb hd)
    (fun i => by rw [reset_total hn hb]; exact hd)).mpr
  intro i j hij
  rw [local_exit,local_exit,hij]

lemma boundary_reset (hm : 0 < m) (hq : ∀ i, m ≤ q i) (hn : ∑ i, q i = 1)
    (hs : ∑ i ∈ side s true, q i = u) (hu : 0 < u) (hv : u < 1/2)
    (hc : Contact u t y) (ht : t < 2) (i j : ι) (hne : i ≠ j) (he : s i = s j) :
    optimum e q (localReset q s (t-1)) = t ∧
      ¬ InternalFloor q (localReset q s (t-1)) s t := by
  refine ⟨reset_sharp e hm hq hn hs hu hv hc ht (by linarith),fun hr => ?_⟩
  have hb := block_positive (reset_network hm hq hn) hs hu (by linarith)
  have hh : blockMass q s (s i) < 1 := by
    have hz : blockMass q s true + blockMass q s false = 1 := (sides_add s q).trans hn
    cases s i <;> linarith [hb true,hb false]
  have hl := hr i j hne he
  rw [localReset,← he,ite_eq_left rfl] at hl
  have hp := hb (s i)
  field_simp at hl
  nlinarith [mul_pos (hm.trans_le (hq j)) (sub_pos.mpr hh)]

end QuantumRelaxation.Cut
