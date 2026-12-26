/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.EntropyCut

/-!
# A rational cut bound for arbitrary finite reversible networks

## i. Overview

Swap the stationary masses of the two sides, preserving their conditional
distributions. The logarithm cancels from the entropy production quotient.
At equal masses the swap is stationary, so use the biased cut estimate.

## ii. Key results

- `swap_test` evaluates both functionals at the swapped distribution.
- `any_cut` applies to every cut with positive mass on both sides.

## iii. Table of contents

- A. Swap identities
- B. Quantum upper bound

## iv. References

Uses the balanced test family of EntropyCut.
-/

@[expose] public section
noncomputable section
open Finset Real ReversibleFlow
namespace QuantumRelaxation.Cut
variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {q : ι → ℝ} {r : ι → ι → ℝ} {m g P T : ℝ} {s : ι → Bool}

/-! ## A. Swap identities -/

/-- Density relative to the equilibrium measure. -/
def ratio (s : ι → Bool) (P T : ℝ) (i : ι) := if s i then T/P else P/T

lemma swap_test_of_balance (hq : ∀ i, 0 < q i)
    (hb : ∀ i j, q i * r i j = q j * r j i) (hnorm : ∑ i, q i = 1)
    (hs : ∑ i ∈ side s true, q i = P) (ht : ∑ i ∈ side s false, q i = T)
    (hp : 0 < P) (ht' : 0 < T) :
    let p := fun i => q i * ratio s P T i
    (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧
    classicalD q p = (T-P)*(log T-log P) ∧
    classicalI q r p = crossing q r s / (P*T) * ((T-P)*(log T-log P)) := by
  have hn := (sides_add s q).trans hnorm
  rw [hs,ht] at hn
  have aux (f : ℝ → ℝ) :
      ∑ i, q i * f (ratio s P T i) = P * f (T/P) + T * f (P/T) := by
    rw [← sides_add s,← hs,← ht]
    rw [sum_mul,sum_mul]
    exact congrArg₂ (· + ·)
      (sum_congr rfl fun i hi => by rw [ratio,on_side true hi]; rfl)
      (sum_congr rfl fun i hi => by rw [ratio,on_side false hi]; rfl)
  refine ⟨fun i => mul_pos (hq i) ?_,?_,?_,?_⟩
  · unfold ratio
    split <;> positivity
  · have he := aux id
    simp only [id_eq,mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ ht'.ne'] at he
    exact he.trans ((add_comm _ _).trans hn)
  · dsimp [classicalD]
    simp only [mul_div_cancel_left₀ _ (hq _).ne',mul_assoc]
    rw [aux (fun u => u * log u),← mul_assoc,← mul_assoc T,
      mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ ht'.ne',
      log_div ht'.ne' hp.ne',log_div hp.ne' ht'.ne']
    ring
  · have he : T/P - P/T = (T-P)/(P*T) := by
      field_simp
      nlinarith [congrArg (fun y => y * (T-P)) hn]
    rw [population_form hb hq,production,div_eq_iff (by norm_num : (2:ℝ) ≠ 0),
      div_eq_mul_inv,crossing,sum_mul,sum_mul,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul,sum_mul,sum_mul]
    refine sum_congr rfl fun j _ => ?_
    cases hi : s i <;> cases hj : s j <;>
      simp [ratio,hi,hj,log_div hp.ne' ht'.ne',log_div ht'.ne' hp.ne']
    · rw [← neg_sub (T/P),he]
      ring
    · rw [he]
      ring

lemma swap_test (h : Network q r m g)
    (hs : ∑ i ∈ side s true, q i = P) (ht : ∑ i ∈ side s false, q i = T)
    (hp : 0 < P) (ht' : 0 < T) :
    let p := fun i => q i * ratio s P T i
    (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧
    classicalD q p = (T-P)*(log T-log P) ∧
    classicalI q r p = crossing q r s / (P*T) * ((T-P)*(log T-log P)) :=
  swap_test_of_balance h.positive h.balance h.norm hs ht hp ht'

/-! ## B. Quantum upper bound -/

/-- No symmetry or cardinality constraint on the two parts. -/
lemma any_cut [Nontrivial ι] (e : OrthonormalBasis ι ℂ H) (h : Network q r m g)
    (hs : ∑ i ∈ side s true, q i = P) (ht : ∑ i ∈ side s false, q i = T)
    (hp : 0 < P) (ht' : 0 < T) :
    optimum e q r ≤ crossing q r s / (P*T) := by
  by_cases he : P = T
  · have hn := (sides_add s q).trans h.norm
    rw [hs,ht] at hn
    have hb : Balanced q s := by
      intro b
      cases b <;> linarith
    rw [show P = 1/2 by linarith,show T = 1/2 by linarith]
    convert cut_upper e h hb using 1
    ring
  obtain ⟨hpos,h1,hd,hi⟩ := swap_test h hs ht hp ht'
  have hl := diagonal_bound e h (sharp_constant e h.positive h.norm h.rates).1 _ hpos h1
  rw [hd,hi] at hl
  refine le_of_mul_le_mul_right hl ?_
  rcases lt_or_gt_of_ne he with hlt | hlt
  · exact mul_pos (sub_pos.mpr hlt) (sub_pos.mpr (log_lt_log hp hlt))
  exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr (log_lt_log ht' hlt))

end QuantumRelaxation.Cut
