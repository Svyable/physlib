/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.EntropyObstruction
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.QubitEntropy

/-!
# Sharp constants for split reversible networks

Split every destination into finitely many sites with prescribed conditional weights.

## i. Overview

The excess of production over a proposed entropy bound is convex in each
conditional density when the proposed coefficient is at most each intensity.
Averaging inside the groups then suffices. Group-constant ratios recover
the original problem exactly.

## ii. Key results

- `split_exact` preserves the sharp population coefficient on the full quantum system.
- `two_groups` evaluates it explicitly for two equal-mass groups.

## iii. Table of contents

- A. Splitting
- B. Optimality
- C. Two groups

## iv. References

Uses the population transfer theorem and the symmetric two-level constant.
-/

@[expose] public section
noncomputable section
open Finset Real ReversibleFlow

namespace QuantumRelaxation

variable {ι κ H : Type*} [Fintype ι] [Fintype κ]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {q : ι → ℝ} {r : ι → ι → ℝ} {k m g : ℝ}

/-! ## A. Splitting -/

/-- Stationary weight after splitting each site. -/
def splitMass (q : ι → ℝ) (v : ι → κ → ℝ) (x : ι × κ) := q x.1 * v x.1 x.2

/-- On arrival at a site, draw its second coordinate independently. -/
def splitRate (r : ι → ι → ℝ) (v : ι → κ → ℝ) (x y : ι × κ) := r x.1 y.1 * v y.1 y.2

variable {v : ι → κ → ℝ}

private lemma split_out (hv : ∀ i, ∑ a, v i a = 1) (x : ι × κ) :
    outRate (splitRate r v) x = outRate r x.1 := by
  simp only [outRate,Fintype.sum_prod_type,splitRate,← mul_sum,hv,mul_one]

private lemma split_in (p : ι × κ → ℝ) (i : ι) (a : κ) :
    incoming (splitRate r v) p (i,a) =
      incoming r (fun j => ∑ b, p (j,b)) i * v i a := by
  simp only [incoming,Fintype.sum_prod_type,splitRate,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private lemma below_log {u t : ℝ} (hu : 0 < u) (ht : 0 < t) :
    u * log (t / u) ≤ t - u := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos ht hu)) hu.le
  rwa [mul_sub,mul_div_cancel₀ _ hu.ne',mul_one] at h

private lemma compare_row {p v : κ → ℝ} {a b Q : ℝ}
    (hp : ∀ j, 0 < p j) (hv : ∀ j, 0 < v j) (hn : ∑ j, v j = 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 < Q) (hs : 0 < ∑ j, p j) :
    (a * (∑ j, p j) - b) * log ((∑ j, p j) / Q) ≤
      ∑ j, (a * p j - b * v j) * log (p j / (Q * v j)) := by
  let P := ∑ j, p j
  have hP : 0 < P := hs
  let L := log (P / Q)
  have hl (j) : (a * p j - b * v j) * L + (a - b / P) * (p j - P * v j) ≤
      (a * p j - b * v j) * log (p j / (Q * v j)) := by
    have hu := mul_pos hP (hv j)
    have he : log (p j / (Q * v j)) = L + log (p j / (P * v j)) := by
      simp only [L,log_div (hp j).ne' (mul_pos hq (hv j)).ne',
        log_div (hp j).ne' hu.ne',log_div hP.ne' hq.ne',
        log_mul hP.ne' (hv j).ne',log_mul hq.ne' (hv j).ne']
      ring
    rw [he]
    have h1 := below_log (hp j) hu
    rw [← inv_div,log_inv] at h1
    have h2 := mul_le_mul_of_nonneg_left (below_log hu (hp j)) (div_nonneg hb hP.le)
    have h3 : b / P * (P * v j * log (p j / (P * v j))) =
        b * v j * log (p j / (P * v j)) := by field_simp
    rw [h3] at h2
    linarith [mul_le_mul_of_nonneg_left h1 ha]
  have ht := sum_le_sum (s := univ) fun j _ => hl j
  simp only [sum_add_distrib,← sum_mul,← mul_sum,sum_sub_distrib,hn,mul_one,
    show ∑ j, p j = P from rfl,sub_self,mul_zero,add_zero] at ht
  exact ht

/-- Slack in the proposed population inequality. -/
def slack (q : ι → ℝ) (r : ι → ι → ℝ) (k : ℝ) (p : ι → ℝ) :=
  classicalI q r p - k * classicalD q p

private lemma slack_sum (p : ι → ℝ) :
    slack q r k p = ∑ i, ((outRate r i - k) * p i - incoming r p i) * log (p i / q i) := by
  rw [slack,classicalI,classicalD,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-! ## B. Optimality -/

lemma split_lift [Nonempty κ] (hq : ∀ i, 0 < q i) (hr : ∀ i j, 0 ≤ r i j)
    (hv : ∀ i a, 0 < v i a) (hn : ∀ i, ∑ a, v i a = 1)
    (hk : ∀ i, k ≤ outRate r i) (hc : PopulationBound q r k) :
    PopulationBound (splitMass q v) (splitRate r v) k := by
  intro p hp hs
  let P := fun i => ∑ a, p (i,a)
  have hP (i) : 0 < P i := sum_pos (fun _ _ => hp _) univ_nonempty
  rw [Fintype.sum_prod_type] at hs
  have ht : 0 ≤ slack q r k P := sub_nonneg.mpr (hc P hP hs)
  apply sub_nonneg.mp
  refine ht.trans (show slack q r k P ≤ slack (splitMass q v) (splitRate r v) k p from ?_)
  rw [slack_sum,slack_sum,Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  simp only [split_out hn,split_in,splitMass]
  exact compare_row (fun j => hp (i,j)) (hv i) (hn i) (sub_nonneg.mpr (hk i))
    (sum_nonneg fun j _ => mul_nonneg (hr j i) (hP j).le) (hq i) (hP i)

lemma split_restrict (hv : ∀ i a, 0 < v i a) (hn : ∀ i, ∑ a, v i a = 1)
    (hc : PopulationBound (splitMass q v) (splitRate r v) k) : PopulationBound q r k := by
  intro p hp hs
  have he (i) : ∑ a, splitMass p v (i,a) = p i := by simp [splitMass,← mul_sum,hn]
  have ht : ∑ x, splitMass p v x = 1 := by rw [Fintype.sum_prod_type]; simpa only [he]
  have hl : 0 ≤ slack (splitMass q v) (splitRate r v) k (splitMass p v) :=
    sub_nonneg.mpr (hc _ (fun _ => mul_pos (hp _) (hv _ _)) ht)
  suffices hh : slack (splitMass q v) (splitRate r v) k (splitMass p v) = slack q r k p by
    rw [hh] at hl
    exact sub_nonneg.mp hl
  rw [slack_sum,slack_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [split_out hn,split_in,he]
  simp only [splitMass,mul_div_mul_right _ _ (hv _ _).ne']
  rw [← one_mul (((outRate r i - k) * p i - incoming r p i) * _),← hn i,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

lemma split_exact [Nontrivial (ι × κ)] [Nonempty κ] (e : OrthonormalBasis (ι × κ) ℂ H)
    (hq : ∀ i, 0 < q i) (hr : ∀ i j, 0 ≤ r i j) (hv : ∀ i a, 0 < v i a)
    (hn : ∀ i, ∑ a, v i a = 1) (hk : ∀ i, k ≤ outRate r i)
    (hc : IsGreatest {a | PopulationBound q r a} k)
    (h : Network (splitMass q v) (splitRate r v) m g) :
    optimum e (splitMass q v) (splitRate r v) = k := by
  refine population_exact e h ⟨split_lift hq hr hv hn hk hc.1, fun a ha =>
    hc.2 (split_restrict hv hn ha)⟩ fun i => ?_
  rw [split_out hn]
  exact hk _

/-! ## C. Two groups -/

open Qubit

private lemma base (a : ℝ) (ha : 0 < a) :
    Network half (rates a (4*a) (4*a)) (1/2) a := by
  refine ⟨by norm_num,ha,fun _ => le_rfl,by norm_num [half,Fin.sum_univ_two],?_,?_,?_,?_⟩
  · intro i j
    unfold rates
    split_ifs <;> positivity
  · intro i j
    simp [half,rates,eq_comm]
  · intro x hx
    simp only [half,Fin.sum_univ_two] at hx
    have he : x 1 = -x 0 := by linarith
    norm_num [quadratic,production,Fin.sum_univ_two,half,rates,he]
    nlinarith [mul_nonneg ha.le (sq_nonneg (x 0))]
  intro i
  fin_cases i <;> simp [rates,Fin.sum_univ_two] <;> linarith

private lemma classical_two {a : ℝ} (ha : 0 < a) :
    IsGreatest {k | PopulationBound half (rates a (4*a) (4*a)) k} (4*a) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  have h := base a ha
  have hs := sharp_constant e h.positive h.norm h.rates
  rw [exact_qubit e ha (by positivity) (by positivity), sharp, min_eq_left (by linarith)] at hs
  refine ⟨diagonal_bound e h hs.1,?_⟩
  intro k hk
  by_contra! hn
  have hmin : PopulationBound half (rates a (4*a) (4*a)) (min k (5*a)) := by
    intro p hp ht
    have hd : 0 ≤ classicalD half p := by
      have hl (i) : p i * log (half i / p i) ≤ half i - p i := below_log (hp i) (h.positive i)
      have hu := sum_le_sum (s := univ) fun i _ => hl i
      rw [sum_sub_distrib,ht,h.norm,sub_self] at hu
      rw [← neg_nonpos,classicalD,← sum_neg_distrib]
      refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) hu
      rw [← inv_div,log_inv,mul_neg,neg_neg]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hd).trans (hk p hp ht)
  have hi (i) : min k (5*a) ≤ outRate (rates a (4*a) (4*a)) i := by
    apply (min_le_right _ _).trans
    fin_cases i <;> simp [outRate,rates,Fin.sum_univ_two] <;> linarith
  exact (not_lt_of_ge (hs.2 (lift_population e h hmin hi))) (lt_min hn (by linarith))

private lemma minorized [Nontrivial ι] (hq : ∀ i, 0 < q i) (hn : ∑ i, q i = 1)
    (hb : ∀ i j, q i * r i j = q j * r j i) {a : ℝ} (ha : 0 < a)
    (hl : ∀ i j, a * q j ≤ r i j) : ∃ m g, Network q r m g := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ q univ_nonempty
  have hr (j k) := (mul_pos ha (hq k)).le.trans (hl j k)
  refine ⟨q i,q i * a,network_of_gap (fun j => hi j (mem_univ _)) (hq i) hn hr hb ?_ ha⟩
  intro x hx
  rw [← reset_form hn x hx]
  unfold production
  rw [← mul_div_assoc, mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun j _ => ?_) (by norm_num)
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_assoc,mul_left_comm a]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hl j k) (hq j).le)
    (mul_self_nonneg _)

private lemma grouped_network [Nonempty κ] {v : Fin 2 → κ → ℝ} {a : ℝ}
    (ha : 0 < a) (hv : ∀ i j, 0 < v i j) (hn : ∀ i, ∑ j, v i j = 1) :
    ∃ m g, Network (splitMass half v) (splitRate (rates a (4*a) (4*a)) v) m g := by
  have hb := base a ha
  refine minorized (fun i => mul_pos (hb.positive _) (hv _ _)) ?_ ?_ ha ?_
  · simp only [Fintype.sum_prod_type,splitMass,← mul_sum,hn,mul_one,hb.norm]
  · intro i j
    unfold splitMass splitRate
    linear_combination v i.1 i.2 * v j.1 j.2 * hb.balance i.1 j.1
  intro i j
  rw [splitMass,splitRate,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hv _ _).le
  unfold half rates
  split_ifs <;> linarith

/-- In any finite group size, with arbitrary positive conditional probabilities,
the entropy constant is four times the inter-group jump rate. -/
lemma two_groups [Nonempty κ] (e : OrthonormalBasis (Fin 2 × κ) ℂ H)
    {v : Fin 2 → κ → ℝ} {a : ℝ} (ha : 0 < a) (hv : ∀ i j, 0 < v i j)
    (hn : ∀ i, ∑ j, v i j = 1)
    : optimum e (splitMass half v) (splitRate (rates a (4*a) (4*a)) v) = 4*a := by
  obtain ⟨m,g,h⟩ := grouped_network ha hv hn
  have hb := base a ha
  refine split_exact e hb.positive hb.rates hv hn ?_ (classical_two ha) h
  intro i
  fin_cases i <;> simp [outRate,rates,Fin.sum_univ_two] <;> linarith

end QuantumRelaxation
