/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.CutVariation

/-!
# Conditional entropy and internal mixing
A block reset floor pays for the entropy lost by projection onto a cut.

## i. Overview
Lumpability makes the supporting plane constant within each side. Internal edges
have zero tangent there, so their full cost is available for conditional entropy.

## ii. Key results
* `mixing_bound` lifts production from block averages to arbitrary positive ratios.

## iii. Table of contents
* A. Block averages
* B. Production comparison

## iv. References
Uses the results in CutVariation.
-/

@[expose] public section
noncomputable section
open Finset Real Filter Topology ReversibleFlow
namespace QuantumRelaxation.Cut

variable {ι : Type*} [Fintype ι] {q x z : ι → ℝ} {r : ι → ι → ℝ}
  {m g a : ℝ} {s : ι → Bool}

/-! ## A. Block averages -/

/-- Stationary mass of a block. -/
def blockMass (q : ι → ℝ) (s : ι → Bool) (b : Bool) := ∑ i ∈ side s b, q i

/-- Off-diagonal domination by conditional resampling at rate a. -/
def InternalFloor (q : ι → ℝ) (r : ι → ι → ℝ) (s : ι → Bool) (a : ℝ) :=
  ∀ i j, i ≠ j → s i = s j → a*q j / blockMass q s (s i) ≤ r i j

variable {f : Bool → ℝ}

lemma block_transfer (hm : ∀ b, ∑ j ∈ side s b, q j*x j = blockMass q s b*f b)
    (w : Bool → ℝ) :
    ∑ i, q i*x i*w (s i) = ∑ i, q i*f (s i)*w (s i) := by
  have he (b) : ∑ i ∈ side s b, q i*x i*w (s i) =
      ∑ i ∈ side s b, q i*f (s i)*w (s i) := by
    calc
      _ = ∑ i ∈ side s b, q i*x i*w b :=
        sum_congr rfl fun i hi => by rw [on_side b hi]
      _ = ∑ i ∈ side s b, q i*f (s i)*w (s i) := by
        rw [← sum_mul,hm,blockMass,sum_mul,sum_mul]
        exact sum_congr rfl fun i hi => by rw [on_side b hi]
  rw [← sides_add s,he,he,sides_add]

lemma block_gap (h : Network q r m g)
    (hm : ∀ b, ∑ j ∈ side s b, q j*x j = blockMass q s b*f b) :
    ∑ i, q i*edgeKL (x i) (f (s i)) =
      classicalD q (fun i => q i*x i) - classicalD q (fun i => q i*f (s i)) := by
  have hl := block_transfer hm (fun b => log (f b))
  have hn := block_transfer hm (fun _ => 1)
  simp only [mul_one] at hn
  rw [density_entropy h,density_entropy h]
  simp only [edgeKL,mul_sub,mul_add,← mul_assoc,sum_add_distrib,sum_sub_distrib]
  linarith only [hl,hn]

lemma block_jensen (h : Network q r m g) (hx : ∀ i, 0 < x i) (hf : ∀ b, 0 < f b)
    (hm : ∀ b, ∑ j ∈ side s b, q j*x j = blockMass q s b*f b) (i : ι) (b : Bool) :
    blockMass q s b * edgeKL (x i) (f b) ≤ ∑ j ∈ side s b, q j*edgeKL (x i) (x j) := by
  calc
    _ = ∑ j ∈ side s b, (q j*((log (x i)-log (f b))*x i)+(1-x i/f b)*(q j*x j)) := by
      rw [sum_add_distrib,← sum_mul,← mul_sum,hm]
      unfold blockMass edgeKL
      have := hf b
      field_simp
      ring
    _ ≤ _ := by
      refine sum_le_sum fun j _ => ?_
      convert mul_le_mul_of_nonneg_left (edge_support (hx i) (hx j) (hx i) (hf b))
        (h.positive j).le using 1
      ring

/-! ## B. Production comparison -/

lemma block_site (hb : ∀ b, 0 < blockMass q s b) (b : Bool) : ∃ i, s i = b := by
  obtain ⟨i,hi⟩ := nonempty_of_sum_ne_zero (show ∑ i ∈ side s b, q i ≠ 0 from (hb b).ne')
  exact ⟨i,on_side b hi⟩

lemma mixing_bound (h : Network q r m g) (hl : Lumpable r s) (hr : InternalFloor q r s a)
    (ha : 0 ≤ a) (hb : ∀ b, 0 < blockMass q s b) (hx : ∀ i, 0 < x i) (hf : ∀ b, 0 < f b)
    (hm : ∀ b, ∑ j ∈ side s b, q j*x j = blockMass q s b*f b) :
    directed q r (fun i => f (s i)) + a*(∑ i, q i*edgeKL (x i) (f (s i))) ≤
      directed q r x := by
  let z := fun i => f (s i)
  choose k hk using block_site hb
  have ht : ∑ i, q i*x i*force r z i = directed q r z := by
    have hw (i) : force r z (k (s i)) = force r z i := by
      unfold z
      rw [force_split r s f hf,force_split r s f hf,hl _ i (hk _),hk]
    have he := block_transfer hm (fun b => force r z (k b))
    simp only [hw] at he
    exact he.trans (force_value h (fun i => hf (s i)))
  change directed q r z + _ ≤ _
  rw [← ht,← plane_sum h,mul_sum,directed]
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  let c := q i*a/blockMass q s (s i)
  have hc : 0 ≤ c := div_nonneg (mul_nonneg (h.positive i).le ha) (hb _).le
  have hj := mul_le_mul_of_nonneg_left (block_jensen h hx hf hm i (s i)) hc
  rw [← mul_assoc,show c*blockMass q s (s i) = q i*a from div_mul_cancel₀ _ (hb _).ne',
    mul_comm (q i) a,mul_assoc,side,sum_filter,mul_sum] at hj
  refine (add_le_add le_rfl hj).trans ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases he : s j = s i
  · have hz : z j = z i := congrArg f he
    rw [ite_eq_left he,hz,sub_self,zero_mul,div_self (hf (s i)).ne',sub_self,zero_mul,
      zero_add,mul_zero,zero_add]
    by_cases hij : i = j
    · subst j
      simp [edgeKL]
    have hd := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hr i j hij he.symm) (h.positive i).le)
      (edge_nonnegative (hx i) (hx j))
    unfold c
    convert hd using 1
    ring
  rw [ite_eq_right he,mul_zero,add_zero]
  exact mul_le_mul_of_nonneg_left (edge_support (hx i) (hx j) (hf _) (hf _))
    (mul_nonneg (h.positive i).le (h.rates i j))

end QuantumRelaxation.Cut
