/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.ResetPrecision

/-!
# A numerical enclosure for the three-site quantum reset rate
The sharp rate is certified within an interval narrower than ten to the minus sixteen.

## i. Overview
Four logarithm estimates determine the signs of two slack and marginal
pairs. The proofs use finite sums with explicit remainders.

## ii. Key results
* `qutrit_bracket` locates the large eigenvalue of the optimal spectrum.
* `qutrit_rate` encloses the optimum for any orthonormal qutrit basis.

## iii. Table of contents
* A. Logarithm certificates
* B. Spectral and rate bounds

## iv. References
Uses the log series remainder in Mathlib.Analysis.SpecialFunctions.Log.Deriv.
-/

@[expose] public section
open Real Finset
namespace QuantumRelaxation.UniformReset

/-! ## A. Logarithm certificates -/

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

lemma left_high :
    |log (0.49932542823385346/(1/3)) - (0.404115053662341693876941)| ≤ 1/10^23 := by
  let d : ℝ := 0.49932542823385346/(1/3)
  let z := (d-1)/(d+1)
  have h := abs_le.mp (sum_range_sub_log_div_le (x := z) (by norm_num [z,d]) 17)
  rw [show (1+z)/(1-z) = d by norm_num [z,d]] at h
  norm_num [z,d,sum_range_succ] at h ⊢
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2]

lemma left_low :
    |log ((1-0.49932542823385346)/(1-1/3)) - (-0.286333838195885512267741)| ≤ 1/10^23 := by
  let d : ℝ := (1-0.49932542823385346)/(1-1/3)
  let z := (d-1)/(d+1)
  have h := abs_le.mp (sum_range_sub_log_div_le (x := z) (by norm_num [z,d]) 17)
  rw [show (1+z)/(1-z) = d by norm_num [z,d]] at h
  norm_num [z,d,sum_range_succ] at h ⊢
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2]

lemma right_high :
    |log (0.49932542823385347/(1/3)) - (0.404115053662341713903960)| ≤ 1/10^23 := by
  let d : ℝ := 0.49932542823385347/(1/3)
  let z := (d-1)/(d+1)
  have h := abs_le.mp (sum_range_sub_log_div_le (x := z) (by norm_num [z,d]) 17)
  rw [show (1+z)/(1-z) = d by norm_num [z,d]] at h
  norm_num [z,d,sum_range_succ] at h ⊢
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2]

lemma right_low :
    |log ((1-0.49932542823385347)/(1-1/3)) - (-0.286333838195885532240794)| ≤ 1/10^23 := by
  let d : ℝ := (1-0.49932542823385347)/(1-1/3)
  let z := (d-1)/(d+1)
  have h := abs_le.mp (sum_range_sub_log_div_le (x := z) (by norm_num [z,d]) 17)
  rw [show (1+z)/(1-z) = d by norm_num [z,d]] at h
  norm_num [z,d,sum_range_succ] at h ⊢
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2]

/-! ## B. Spectral and rate bounds -/

lemma left_test :
    0 < binarySlack (1/3) 1.9616491473608920893 0.49932542823385346 ∧
    marginal (1/3) 1.9616491473608920893 0.49932542823385346 < 0 := by
  have a := abs_le.mp left_high
  have b := abs_le.mp left_low
  norm_num [binarySlack,term,marginal,slope] at a b ⊢
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

lemma right_test :
    binarySlack (1/3) 1.9616491473608920894 0.49932542823385347 < 0 ∧
    0 < marginal (1/3) 1.9616491473608920894 0.49932542823385347 := by
  have a := abs_le.mp right_high
  have b := abs_le.mp right_low
  norm_num [binarySlack,term,marginal,slope] at a b ⊢
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

/-- The unique large eigenvalue lies in an interval of width ten to the minus seventeen. -/
lemma qutrit_bracket {t x : ℝ} (h : Contact (1/3) t x) :
    0.49932542823385346 ≤ x ∧ x ≤ 0.49932542823385347 :=
  ⟨bracket_left (by norm_num) h (by norm_num) (by norm_num) left_test.1.le left_test.2.le,
    bracket_right (by norm_num) h (by norm_num) (by norm_num) right_test.1.le right_test.2.le⟩

/-- A concrete instance of the arbitrary-precision certificate. -/
lemma qutrit_certificate : RateCertificate (1/3) 0.49932542823385346 0.49932542823385347
    1.9616491473608920893 1.9616491473608920894 1.9616491473608920 1.9616491473608920894 := by
  refine ⟨by norm_num [Set.mem_Ioo],by norm_num [Set.mem_Ioo],left_test.1,left_test.2,
    right_test.1,right_test.2,by norm_num,?_,right_test.1⟩
  have a := abs_le.mp right_high
  have b := abs_le.mp right_low
  norm_num at a b ⊢
  linarith only [a.2,b.1]

/-- A certified enclosure of the optimal quantum MLSI constant for uniform qutrit reset. -/
lemma qutrit_rate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : OrthonormalBasis (Fin 3) ℂ H) :
    let q := fun _ : Fin 3 => (1:ℝ)/3
    1.9616491473608920 < optimum e q (refresh q) ∧ optimum e q (refresh q) < 1.9616491473608920894 := by
  obtain ⟨x,hx,_⟩ := optimal_contact e (u := 1/3) (by norm_num) (by norm_num) (by simp)
  have h := qutrit_certificate.sound (by norm_num) hx
  norm_num at h ⊢
  exact h

end QuantumRelaxation.UniformReset
