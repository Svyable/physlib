/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.ResetThreshold

/-!
# Variations of a reset extremizer

## i. Overview

At a faithful extremizer one may move mass between any two entries.
Below rate two, an entry below equilibrium and an unchanged entry have
incompatible first derivatives.

## ii. Key results

- `stationary` gives the pairwise Euler equation.
- `no_unchanged` rules out every unchanged coordinate away from equilibrium.

## iii. Table of contents

- A. Pair variations
- B. Rigidity

## iv. References

Uses the spectral reduction in ResetSpectrum.
-/

@[expose] public section
noncomputable section
open Finset Real Filter Topology
namespace QuantumRelaxation.UniformReset

variable {ι : Type*} [Fintype ι] {p : ι → ℝ} {u t : ℝ}

/-! ## A. Pair variations -/

/-- Contribution of one eigenvalue to the slack at rate t. -/
def term (u t x : ℝ) := (x-u-t*x) * log (x/u)

/-- Marginal slack under a change in one eigenvalue. -/
def slope (u t x : ℝ) := (1-t) * log (x/u) + (1-u/x-t)

lemma term_deriv (hu : 0 < u) (t : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (term u t) (slope u t x) x := by
  have hi := hasDerivAt_id' x
  have hl := (hi.div_const u).log (div_pos hx hu).ne'
  convert (((hi.sub_const u).sub (hi.const_mul t)).mul hl) using 1
  · rfl
  simp [slope]
  field_simp

lemma slack_sum (u t : ℝ) (p : ι → ℝ) :
    ∑ i, term u t (p i) = loss u p - t * entropy u p := by
  simp only [loss,entropy,term,sub_mul,sum_sub_distrib,mul_sum,mul_assoc]

lemma pair_min (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    (ha : ∀ q : ι → ℝ, (∀ i, 0 < q i) → ∑ i, q i = 1 → t * entropy u q ≤ loss u q)
    (he : loss u p = t * entropy u p) (i j : ι) (hij : i ≠ j) :
    IsLocalMin (fun z => term u t (p i + z) + term u t (p j - z)) 0 := by
  classical
  let f := fun z => term u t (p i + z) + term u t (p j - z)
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr (hp i)) (hp j)] with z hz
  let q := fun k => if k = i then p i + z else if k = j then p j - z else p k
  have hq (k) : 0 < q k := by
    unfold q
    split_ifs <;> first | exact hp _ | linarith [hz.1,hz.2]
  have diff (g : ℝ → ℝ) :
      (∑ k, g (q k)) - ∑ k, g (p k) =
      g (p i + z) - g (p i) + (g (p j - z) - g (p j)) := by
    rw [← sum_sub_distrib]
    have hh : ∀ k ∈ univ, k ∉ ({i,j} : Finset ι) → g (q k) - g (p k) = 0 := by
      intro k _ hk
      simp only [mem_insert,mem_singleton,not_or] at hk
      simp [q,hk.1,hk.2]
    rw [← sum_subset (subset_univ _) hh,sum_pair hij]
    simp [q,Ne.symm hij]
  have h1 : ∑ k, q k = 1 := by
    have hh := diff id
    simp only [id_eq,hn] at hh
    linarith
  have hh := diff (term u t)
  rw [slack_sum,slack_sum,he] at hh
  change f 0 ≤ f z
  simp only [f,add_zero,sub_zero]
  linarith [ha q hq h1]

lemma stationary (hu : 0 < u) (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    (ha : ∀ q : ι → ℝ, (∀ i, 0 < q i) → ∑ i, q i = 1 → t * entropy u q ≤ loss u q)
    (he : loss u p = t * entropy u p) (i j : ι) : slope u t (p i) = slope u t (p j) := by
  classical
  by_cases hij : i = j
  · rw [hij]
  have hm := pair_min hp hn ha he i j hij
  have h1 := (hasDerivAt_id' (0 : ℝ)).const_add (p i)
  have h2 := (hasDerivAt_id' (0 : ℝ)).const_sub (p j)
  have hd := ((term_deriv hu t (show 0 < p i + 0 by simpa using hp i)).comp 0 h1).add
    ((term_deriv hu t (show 0 < p j - 0 by simpa using hp j)).comp 0 h2)
  have hh := hm.hasDerivAt_eq_zero hd
  simp only [add_zero,sub_zero,mul_one,mul_neg] at hh
  linarith

/-! ## B. Rigidity -/

lemma no_unchanged (hu : 0 < u) (hn : ∑ _i : ι, u = 1) (ht : t < 2)
    (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (ha : ∀ q : ι → ℝ, (∀ i, 0 < q i) → ∑ i, q i = 1 → t * entropy u q ≤ loss u q)
    (he : loss u p = t * entropy u p) (hj : ∃ j, p j = u) : ∀ i, p i = u := by
  obtain ⟨j,hj⟩ := hj
  have lower (i) : u ≤ p i := by
    by_contra! h
    have hh := stationary hu hp h1 ha he i j
    rw [hj,slope,slope,div_self hu.ne',log_one] at hh
    have hl := log_le_sub_one_of_pos (div_pos hu (hp i))
    have hm := log_lt_log (hp i) h
    rw [log_div hu.ne' (hp i).ne'] at hl
    rw [log_div (hp i).ne' hu.ne'] at hh
    nlinarith
  intro i
  by_contra hh
  have hlt := sum_lt_sum (s := univ) (fun j _ => lower j)
    ⟨i,mem_univ i,lt_of_le_of_ne (lower i) (Ne.symm hh)⟩
  exact hlt.ne (hn.trans h1.symm)

end QuantumRelaxation.UniformReset
