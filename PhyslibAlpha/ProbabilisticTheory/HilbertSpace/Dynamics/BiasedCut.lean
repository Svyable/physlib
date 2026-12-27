/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.BiasedContact
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.EntropyCut

/-!
# Optimal unequal-mass cut bounds for quantum MLSI
A reversible network admits a sharp upper test on each unbalanced cut.

## i. Overview
Redistribute probability between the sides, keeping the conditional laws
fixed. The entropy becomes binary and the dissipation scales by the total
crossing flow divided by twice the variance of the cut indicator.

## ii. Key results
* `cut_greatest` proves optimality within the two-level family.
* `quantum_cut_bound` transfers the result to the full quantum problem.

## iii. Table of contents
* A. Two-level identities
* B. Exact restricted optimum

## iv. References
Extends EntropyCut using the binary contact from BiasedContact.
-/

@[expose] public section
noncomputable section
open Finset Real ReversibleFlow
namespace QuantumRelaxation.Cut
open UniformReset

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {q : ι → ℝ} {r : ι → ι → ℝ} {m g u t x : ℝ} {s : ι → Bool}

/-! ## A. Two-level identities -/

/-- Likelihood ratio for assigning the true side mass x instead of u. -/
def splitRatio (s : ι → Bool) (u x : ℝ) (i : ι) :=
  if s i then x/u else (1-x)/(1-u)

/-- Crossing includes both directions, hence the factor two. -/
def speed (q : ι → ℝ) (r : ι → ι → ℝ) (s : ι → Bool) (u : ℝ) :=
  crossing q r s / (2*u*(1-u))

lemma split_sum (hn : ∑ i, q i = 1) (hs : ∑ i ∈ side s true, q i = u)
    (hu : 0 < u) (hv : u < 1) (x : ℝ) (f : ℝ → ℝ) :
    ∑ i, q i * splitRatio s u x i * f (splitRatio s u x i) =
      x*f (x/u) + (1-x)*f ((1-x)/(1-u)) := by
  have hz : ∑ i ∈ side s false, q i = 1-u := by
    linarith only [sides_add s q,hn,hs]
  have he (b : Bool) :
      ∑ i ∈ side s b, q i * splitRatio s u x i * f (splitRatio s u x i) =
      (∑ i ∈ side s b, q i) * (if b then x/u else (1-x)/(1-u)) *
        f (if b then x/u else (1-x)/(1-u)) := by
    rw [sum_mul,sum_mul]
    exact sum_congr rfl fun i hi => by rw [splitRatio,on_side b hi]
  rw [← sides_add s,he,he,hs,hz]
  simp only [Bool.false_eq_true,↓reduceIte,mul_div_cancel₀ _ hu.ne',
    mul_div_cancel₀ _ (sub_pos.mpr hv).ne']

lemma split_entropy (h : Network q r m g) (hs : ∑ i ∈ side s true, q i = u)
    (hu : 0 < u) (hv : u < 1) (x : ℝ) :
    classicalD q (fun i => q i * splitRatio s u x i) = binaryEntropy u x := by
  rw [classicalD,binaryEntropy,← split_sum h.norm hs hu hv x log]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_div_cancel_left₀ _ (h.positive i).ne']

lemma split_loss (h : Network q r m g) (s : ι → Bool) (hu : 0 < u) (hv : u < 1) (x : ℝ) :
    classicalI q r (fun i => q i * splitRatio s u x i) =
      speed q r s u * binarySlack u 0 x := by
  have hw := sub_pos.mpr hv
  have he : (x/u-(1-x)/(1-u)) * (log (x/u)-log ((1-x)/(1-u))) =
      binarySlack u 0 x / (u*(1-u)) := by
    unfold binarySlack term
    field_simp
    ring
  rw [population_form h.balance h.positive,production,div_eq_iff (by norm_num : (2:ℝ) ≠ 0)]
  have ht : speed q r s u * binarySlack u 0 x * 2 =
      crossing q r s * (binarySlack u 0 x / (u*(1-u))) := by
    unfold speed
    field_simp
  rw [ht,← he,crossing,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun j _ => ?_
  cases hi : s i <;> cases hj : s j <;> simp only [splitRatio,hi,hj,Bool.false_eq_true,
    Bool.true_eq_false,↓reduceIte] <;> ring

/-! ## B. Exact restricted optimum -/

/-- Admissible coefficients for densities constant relative to equilibrium on each side. -/
def cutRates (q : ι → ℝ) (r : ι → ι → ℝ) (s : ι → Bool) (u : ℝ) : Set ℝ :=
  {a | ∀ y : ℝ, 0 < y → y < 1 →
    a * classicalD q (fun i => q i * splitRatio s u y i) ≤
      classicalI q r (fun i => q i * splitRatio s u y i)}

lemma cut_greatest (h : Network q r m g) (hs : ∑ i ∈ side s true, q i = u)
    (hu : 0 < u) (hv : u < 1/2) (hc : Contact u t x) (ht : t < 2) :
    IsGreatest (cutRates q r s u) (speed q r s u * t) := by
  have hv' : u < 1 := by linarith
  have hp : 0 ≤ speed q r s u :=
    div_nonneg (crossing_nonneg h s) (mul_nonneg (by positivity) (sub_pos.mpr hv').le)
  constructor
  · intro y hy hy'
    rw [split_entropy h hs hu hv',split_loss h s hu hv']
    have he := binary_global hu hv hc ht hy hy'
    rw [slack_change u t 0 y] at he
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [he]) hp
  intro a ha
  have he := ha x (hu.trans hc.2.1) hc.2.2.1
  rw [split_entropy h hs hu hv',split_loss h s hu hv',
    slack_change u 0 t x,hc.2.2.2.1,zero_add,sub_zero,← mul_assoc] at he
  exact le_of_mul_le_mul_right he (binaryEntropy_pos hu hc.2.1 hc.2.2.1)

/-- A diagonal test supplies an upper bound on the full quantum rate. -/
lemma quantum_cut_bound [Nontrivial ι] (e : OrthonormalBasis ι ℂ H)
    (h : Network q r m g) (hs : ∑ i ∈ side s true, q i = u)
    (hu : 0 < u) (hv : u < 1/2) (hc : Contact u t x) (ht : t < 2) :
    optimum e q r ≤ speed q r s u * t := by
  apply (cut_greatest h hs hu hv hc ht).2
  intro y hy hy'
  apply diagonal_bound e h (sharp_constant e h.positive h.norm h.rates).1
  · intro i
    have hw : 0 < 1-u := by linarith
    have hz := sub_pos.mpr hy'
    apply mul_pos (h.positive i)
    unfold splitRatio
    split <;> positivity
  simpa using split_sum h.norm hs hu (by linarith) y (fun _ => 1)

end QuantumRelaxation.Cut
