/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.CutMixing

/-!
# Mixing from both destination blocks
An edge crossing a cut can dissipate conditional entropy.

## i. Overview
Subtract the supporting plane at the block averages. In each row the remainder
on either destination block controls the same source entropy. Minimizing the
scaled rates separately gives a finite test even when one block is a singleton.

## ii. Key results
* `row_gain` adds the two contributions.
* `pair_mixing` compares production with its two-level projection.

## iii. Table of contents
* A. Entropy remainder
* B. Finite comparison

## iv. References
Uses the supporting planes and conditional means from CutGradient and CutMixing.
-/

@[expose] public section
noncomputable section
open Finset Real ReversibleFlow
namespace QuantumRelaxation.Cut

variable {ι : Type*} [Fintype ι] {q x : ι → ℝ} {r : ι → ι → ℝ}
  {m g a : ℝ} {s : ι → Bool} {f : Bool → ℝ}

/-! ## A. Entropy remainder -/

/-- Excess over the tangent at the pair of block means. -/
def excess (u v b c : ℝ) := edgeKL u v - ((log b-log c)*u + (1-b/c)*v)

lemma excess_average (h : Network q r m g) (hx : ∀ i, 0 < x i) (hf : ∀ b, 0 < f b)
    (hm : ∀ b, ∑ j ∈ side s b, q j*x j = blockMass q s b*f b) (i : ι) (b : Bool) :
    blockMass q s b * edgeKL (x i) (f (s i)) ≤
      ∑ j ∈ side s b, q j * excess (x i) (x j) (f (s i)) (f (s j)) := by
  have ht : ∑ j ∈ side s b, q j * excess (x i) (x j) (f (s i)) (f (s j)) =
      (∑ j ∈ side s b, q j * edgeKL (x i) (x j)) -
      blockMass q s b * ((log (f (s i))-log (f b))*x i) -
      (1-f (s i)/f b)*(blockMass q s b*f b) := by
    rw [← hm,blockMass,sum_mul,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [excess,on_side b hj]
    ring
  rw [ht]
  refine le_trans ?_ (sub_le_sub (sub_le_sub (block_jensen h hx hf hm i b) le_rfl) le_rfl)
  have := hf b
  unfold edgeKL
  apply le_of_eq
  field_simp
  ring

/-! ## B. Finite comparison -/

/-- Only off-diagonal destinations enter the classical production. -/
def PairFloor (q : ι → ℝ) (r : ι → ι → ℝ) (s : ι → Bool) (a : ℝ) :=
  ∀ i j k, i ≠ j → i ≠ k → s j = true → s k = false →
    a ≤ blockMass q s true * (r i j / q j) + blockMass q s false * (r i k / q k)

lemma row_gain (h : Network q r m g) (hx : ∀ i, 0 < x i) (hf : ∀ b, 0 < f b)
    (hm : ∀ b, ∑ j ∈ side s b, q j*x j = blockMass q s b*f b)
    (hbpos : ∀ b, 0 < blockMass q s b) (hr : PairFloor q r s a) (i : ι) :
    a * edgeKL (x i) (f (s i)) ≤
      ∑ j, r i j * excess (x i) (x j) (f (s i)) (f (s j)) := by
  classical
  let E := fun j => excess (x i) (x j) (f (s i)) (f (s j))
  have hn (j) : 0 ≤ E j :=
    sub_nonneg.mpr (edge_support (hx i) (hx j) (hf _) (hf _))
  have hz : E i = 0 := by simp [E,excess,edgeKL,(hf _).ne']
  have hall : 0 ≤ ∑ j, r i j * E j :=
    sum_nonneg fun j _ => mul_nonneg (h.rates i j) (hn j)
  by_cases he : x i = f (s i)
  · rw [show edgeKL (x i) (f (s i)) = 0 by simp [he,edgeKL],mul_zero]
    exact hall
  have aux (b : Bool) : ∃ j, i ≠ j ∧ s j = b ∧
      blockMass q s b * (r i j / q j) * edgeKL (x i) (f (s i)) ≤
        ∑ k ∈ side s b, r i k * E k := by
    have hb : ((side s b).erase i).Nonempty := by
      by_contra hn'
      have hsub (j) (hj : j ∈ side s b) : j = i := by
        by_contra hji
        exact hn' ⟨j,mem_erase.mpr ⟨hji,hj⟩⟩
      have hi : i ∈ side s b := by
        obtain ⟨j,hj⟩ := nonempty_of_sum_ne_zero
          (show ∑ j ∈ side s b, q j ≠ 0 from (hbpos b).ne')
        rwa [hsub j hj] at hj
      have hs : side s b = {i} := by
        ext j
        simp only [mem_singleton]
        exact ⟨hsub j,fun hji => hji.symm ▸ hi⟩
      have ht := hm b
      simp only [blockMass,hs,sum_singleton] at ht
      exact he ((mul_left_cancel₀ (h.positive i).ne' ht).trans (congrArg f (on_side b hi).symm))
    obtain ⟨j,hj,hmin⟩ := exists_min_image _ (fun j => r i j / q j) hb
    refine ⟨j,(mem_erase.mp hj).1.symm,on_side b (mem_erase.mp hj).2,?_⟩
    rw [mul_comm (blockMass _ _ _),mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (excess_average h hx hf hm i b)
      (div_nonneg (h.rates i j) (h.positive j).le)) ?_
    rw [mul_sum]
    refine sum_le_sum fun k hk => ?_
    change _ * (q k * E k) ≤ _
    by_cases hki : k = i
    · simp [hki,hz]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((le_div_iff₀ (h.positive k)).mp (hmin k (mem_erase.mpr ⟨hki,hk⟩))) (hn k)
  obtain ⟨j,hj,hsj,hj'⟩ := aux true
  obtain ⟨k,hk,hsk,hk'⟩ := aux false
  refine le_trans (mul_le_mul_of_nonneg_right (hr i j k hj hk hsj hsk)
    (edge_nonnegative (hx i) (hf _))) ?_
  rw [add_mul,← sides_add s]
  exact add_le_add hj' hk'

lemma pair_mixing (h : Network q r m g) (hl : Lumpable r s) (hr : PairFloor q r s a)
    (hb : ∀ b, 0 < blockMass q s b) (hx : ∀ i, 0 < x i) (hf : ∀ b, 0 < f b)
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
  rw [← ht,← plane_sum h,mul_sum,directed,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm a,← le_sub_iff_add_le',← sum_sub_distrib]
  refine le_trans (mul_le_mul_of_nonneg_left (row_gain h hx hf hm hb hr i) (h.positive i).le) ?_
  rw [mul_sum]
  exact sum_le_sum fun j _ => le_of_eq (by unfold excess z; ring)

/-- Discarding the opposite block recovers the internal-only criterion. -/
lemma pair_of_internal (h : Network q r m g) (hb : ∀ b, 0 < blockMass q s b)
    (hr : InternalFloor q r s a) : PairFloor q r s a := by
  intro i j k hij hik hj hk
  have aux (l) (hil : i ≠ l) (he : s i = s l) :
      a ≤ blockMass q s (s l) * (r i l / q l) := by
    have ht := hr i l hil he
    rw [he,div_le_iff₀ (hb _)] at ht
    rw [← mul_div_assoc,le_div_iff₀ (h.positive l),mul_comm (blockMass _ _ _)]
    exact ht
  cases hi : s i
  · apply le_add_of_nonneg_of_le (mul_nonneg (hb _).le (div_nonneg (h.rates i j) (h.positive j).le))
    simpa only [hk] using aux k hik (hi.trans hk.symm)
  apply le_add_of_le_of_nonneg _ (mul_nonneg (hb _).le (div_nonneg (h.rates i k) (h.positive k).le))
  simpa only [hj] using aux j hij (hi.trans hj.symm)

end QuantumRelaxation.Cut
