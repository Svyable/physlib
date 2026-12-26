/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.PopulationReduction

/-!
# A nonlinear obstruction to twice the spectral rate

A binary perturbation at one seventh of the stationary mass lowers the entropy rate.

## i. Overview

For the reset network every centered population mode has rate one.
Every coherence also has damping rate one. The entropy inequality already
fails above 9/5 on a diagonal input with only two distinct ratios.

## ii. Key results

- `reset_form` computes the centered Dirichlet form.
- `seventh_bound` gives an explicit upper bound for every such reset.

## iii. Table of contents

- A. Reset
- B. Test state

## iv. References

Rates include the rank-one diagonal jumps.
-/

@[expose] public section
noncomputable section
open Finset Real ReversibleFlow

namespace QuantumRelaxation

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {q : ι → ℝ} {m : ℝ}

/-! ## A. Reset -/

/-- The reset jump from i to j has intensity q j. -/
def refresh (q : ι → ℝ) (_ j : ι) := q j

lemma reset_form (hn : ∑ i, q i = 1) (x : ι → ℝ) (hx : ∑ i, q i * x i = 0) :
    production (fun i j => q i * q j) x x = quadratic q x := by
  have h := pairing (fun i j => q i * q j) (fun i j => mul_comm _ _) x x
  have hi (i) : inflow (fun i j => q i * q j) x i = -(q i * x i) := by
    simp only [inflow,mul_assoc,mul_sub, sum_sub_distrib,← mul_sum,← sum_mul,hn,hx]
    ring
  rw [← neg_inj,← h,quadratic,← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by rw [hi]; ring

lemma reset_network (hm : 0 < m) (hq : ∀ i, m ≤ q i) (hn : ∑ i, q i = 1) :
    Network q (refresh q) m 1 := by
  refine ⟨hm,one_pos,hq,hn,fun _ j => hm.le.trans (hq j),fun i j => mul_comm _ _,
    fun x hx => ?_,fun _ => hn.ge⟩
  rw [one_mul]
  exact (reset_form hn x hx).ge

/-! ## B. Test state -/

/-- A single site of mass 1/7 suffices. In particular the uniform seven-state
reset has entropy constant strictly below twice its spectral rate. -/
lemma seventh_bound [Nontrivial ι] (e : OrthonormalBasis ι ℂ H)
    (hm : 0 < m) (hq : ∀ i, m ≤ q i) (hn : ∑ i, q i = 1)
    (i : ι) (hi : q i = 1 / 7) :
    optimum e q (refresh q) ≤ 9 / 5 := by
  classical
  have h := reset_network hm hq hn
  have hb := diagonal_bound e h (sharp_constant e h.positive hn h.rates).1
  let p := fun j => if i = j then 4 * q j else q j / 2
  have hp (j) : 0 < p j := by have := h.positive j; unfold p; split <;> positivity
  have hs : ∑ j, q j / 2 = 1 / 2 := by rw [← sum_div,hn]
  have ht : ∑ j, p j = 1 := by
    have he (j) : p j = q j / 2 + if i = j then 1 / 2 else 0 := by
      by_cases hij : i = j
      · subst j; simp [p,hi]; norm_num
      simp [p,hij]
    simp only [he,sum_add_distrib,hs]
    norm_num
  have hl (j) : log (p j / q j) = (if i = j then 3 * log 2 else 0) - log 2 := by
    have hh := (h.positive j).ne'
    by_cases hij : i = j
    · simp only [p,hij,ite_true,mul_div_cancel_right₀ _ (h.positive j).ne']
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num,log_pow]
      push_cast
      ring
    simp only [p,hij,ite_false,zero_sub]
    rw [show q j / 2 / q j = 2⁻¹ by field_simp, log_inv]
  have hr (j) : incoming (refresh q) p j = q j := by
    simp only [incoming,refresh,← mul_sum,ht,mul_one]
  have hd : classicalD q p = 5 / 7 * log 2 := by
    simp only [classicalD,hl,mul_sub,sum_sub_distrib,← sum_mul,ht,mul_ite,mul_zero]
    simp [p,hi]
    ring
  have he : classicalI q (refresh q) p = 9 / 7 * log 2 := by
    have ho (j) : outRate (refresh q) j = 1 := hn
    simp only [classicalI,hr,ho,one_mul,hl,mul_sub,sum_sub_distrib,← sum_mul,
      ht,hn,mul_ite,mul_zero]
    simp [p,hi]
    ring
  have hh := hb p hp ht
  rw [hd,he] at hh
  apply le_of_mul_le_mul_right _ (log_pos (by norm_num : (1 : ℝ) < 2))
  linarith

end QuantumRelaxation
