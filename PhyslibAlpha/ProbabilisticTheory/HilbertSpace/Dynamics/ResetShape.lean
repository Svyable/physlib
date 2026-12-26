/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.ResetSharpWidth

/-!
# Structure of sharp uniform reset spectra

## i. Overview

The marginal slack first increases and then decreases. A constrained
minimum cannot place two entries on the decreasing branch. Thus a
nontrivial sharp spectrum below rate two has one large eigenvalue and
a common smaller eigenvalue at every other index.

## ii. Key results

- `shape` identifies the two multiplicities from the Euler equation.
- `attained_shape` constructs such an extremizer in every dimension above two.

## iii. Table of contents

- A. Curvature
- B. Shape of an extremizer
- C. Attainment

## iv. References

Uses the first and second order tests along mass transfers.
-/

@[expose] public section
noncomputable section
open Finset Real Filter Topology
namespace QuantumRelaxation.UniformReset

variable {u t x y : ℝ}

/-! ## A. Curvature -/

private lemma curvature (hu : 0 < u) (t : ℝ) (hx : 0 < x) :
    HasDerivAt (slope u t) ((u-(t-1)*x)/x^2) x := by
  have hi := hasDerivAt_id' x
  have hl := (hi.div_const u).log (div_pos hx hu).ne'
  have hr := (((hi.inv hx.ne').const_mul u).const_sub 1).sub_const t
  have hd := (hl.const_mul (1-t)).add hr
  simp only [← div_eq_mul_inv] at hd
  convert hd using 1
  · funext z
    simp [slope,div_eq_mul_inv]
  simp
  field_simp
  ring

private lemma rising (hu : 0 < u) (hx : 0 < x) (hxy : x < y)
    (hy : (t-1)*y ≤ u) : slope u t x < slope u t y := by
  have hm : StrictMonoOn (slope u t) (Set.Icc x y) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun z hz => (curvature hu t (hx.trans_le hz.1)).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro z hz
    have hp := hx.trans hz.1
    rw [(curvature hu t hp).deriv]
    refine div_pos (sub_pos.mpr ?_) (by positivity)
    rcases le_or_gt t 1 with hl | hl
    · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) hp.le) hu
    exact (mul_lt_mul_of_pos_left hz.2 (sub_pos.mpr hl)).trans_le hy
  exact hm ⟨le_rfl,hxy.le⟩ ⟨hxy.le,le_rfl⟩ hxy

private lemma falling (hu : 0 < u) (hx : 0 < x) (hxy : x < y)
    (hl : u < (t-1)*x) : slope u t y < slope u t x := by
  have ht : 0 < t-1 := pos_of_mul_pos_left (hu.trans hl) hx.le
  have hm : StrictAntiOn (slope u t) (Set.Icc x y) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun z hz => (curvature hu t (hx.trans_le hz.1)).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro z hz
    have hp := hx.trans hz.1
    rw [(curvature hu t hp).deriv]
    exact div_neg_of_neg_of_pos (sub_neg.mpr (hl.trans
      (mul_lt_mul_of_pos_left hz.1 ht))) (by positivity)
  exact hm ⟨le_rfl,hxy.le⟩ ⟨hxy.le,le_rfl⟩ hxy

private lemma no_double (hu : 0 < u) (hx : 0 < x) (hl : u < (t-1)*x)
    (hm : IsLocalMin (fun z => term u t (x+z) + term u t (x-z)) 0) : False := by
  let f := fun z => term u t (x+z) + term u t (x-z)
  have hh : ∀ᶠ z in 𝓝 (0:ℝ), u < (t-1)*(x-z) := by
    have hc : Continuous (fun z : ℝ => (t-1)*(x-z)) := by fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by simpa using hl))
  have he : ∀ᶠ z in 𝓝 (0:ℝ), f 0 ≤ f z := hm
  obtain ⟨a,⟨ha,ha',ha''⟩,ha0⟩ := (((hh.and (he.and (gt_mem_nhds hx))).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  have ha0' : 0 < a := ha0
  have hder (z : ℝ) (hz : z ∈ Set.Icc 0 a) :
      HasDerivAt f (slope u t (x+z) - slope u t (x-z)) z := by
    have h1 := (hasDerivAt_id' z).const_add x
    have h2 := (hasDerivAt_id' z).const_sub x
    have hd := ((term_deriv hu t (show 0 < x+z by linarith [hz.1])).comp z h1).add
      ((term_deriv hu t (show 0 < x-z by linarith [hz.2])).comp z h2)
    simpa only [mul_one,mul_neg,sub_eq_add_neg] using hd
  have ht : 0 < t-1 := pos_of_mul_pos_left (hu.trans hl) hx.le
  have hf : StrictAntiOn f (Set.Icc 0 a) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun z hz => (hder z hz).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro z hz
    rw [(hder z ⟨hz.1.le,hz.2.le⟩).deriv]
    exact sub_neg.mpr (falling hu (by linarith [hz.2]) (by linarith [hz.1])
      (ha.trans (mul_lt_mul_of_pos_left (by linarith [hz.2]) ht)))
  exact (hf ⟨le_rfl,ha0'.le⟩ ⟨ha0'.le,le_rfl⟩ ha0').not_ge ha'

/-! ## B. Shape of an extremizer -/

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma shape {p : ι → ℝ} [Nonempty ι] (hu : 0 < u) (hn : ∑ _i : ι, u = 1)
    (ht : t < 2) (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (ha : ∀ q : ι → ℝ, (∀ i, 0 < q i) → ∑ i, q i = 1 → t * entropy u q ≤ loss u q)
    (he : loss u p = t * entropy u p) (hf : ∀ i, p i ≠ u) :
    ∃ i y, 0 < y ∧ y < u ∧ u < p i ∧ ∀ j, j ≠ i → p j = y := by
  obtain ⟨l,hl⟩ : ∃ l, p l < u := by
    by_contra! hh
    exact (sum_lt_sum_of_nonempty univ_nonempty
      (fun i _ => lt_of_le_of_ne (hh i) (hf i).symm)).ne (hn.trans h1.symm)
  obtain ⟨i,hi⟩ : ∃ i, u < p i := by
    by_contra! hh
    exact (sum_lt_sum_of_nonempty univ_nonempty
      (fun i _ => lt_of_le_of_ne (hh i) (hf i))).ne (h1.trans hn.symm)
  have hs := stationary hu hp h1 ha he
  have large (j) (hj : u < p j) : u < (t-1)*p j := by
    by_contra! hc
    exact (rising hu (hp l) (hl.trans hj) hc).ne (hs l j)
  have small (j) (hj : p j < u) : (t-1)*p j ≤ u := by nlinarith [hp j]
  refine ⟨i,p l,hp l,hl,hi,?_⟩
  intro j hj
  rcases lt_or_gt_of_ne (hf j) with h | h
  · rcases lt_trichotomy (p j) (p l) with hlt | heq | hgt
    · exact ((rising hu (hp j) hlt (small l hl)).ne (hs j l)).elim
    · exact heq
    exact ((rising hu (hp l) hgt (small j h)).ne (hs l j)).elim
  exfalso
  rcases lt_trichotomy (p j) (p i) with hlt | heq | hgt
  · exact (falling hu (hp j) hlt (large j h)).ne (hs i j)
  · have hm := pair_min hp h1 ha he j i hj
    rw [heq] at hm
    exact no_double hu (hp i) (large i hi) hm
  exact (falling hu (hp i) hgt (large i hi)).ne (hs j i)

/-! ## C. Attainment -/

lemma attained_shape [Nontrivial ι] (e : OrthonormalBasis ι ℂ H)
    (hu : 0 < u) (hn : ∑ _i : ι, u = 1) (hc : 2 < Fintype.card ι) :
    let t := optimum e (fun _ => u) (refresh fun _ => u)
    ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧ loss u p = t * entropy u p ∧
      0 < entropy u p ∧ ∃ i y, 0 < y ∧ y < u ∧ u < p i ∧ ∀ j, j ≠ i → p j = y := by
  classical
  obtain ⟨i,j,k,hij,hik,hjk⟩ := Fintype.two_lt_card_iff.mp hc
  have ht := below_two e hu hn hij hik hjk
  have h := reset_network hu (fun _ : ι => le_rfl) hn
  obtain ⟨_,hs⟩ := matching_sequence e h.positive hn
  obtain ⟨z,_,hz⟩ := hs _ h.rates
  obtain ⟨ρ,φ,hφ,hx⟩ := spectral_subsequence (fun n => (z n).val)
  have hf := limit_moves hu hn ht (fun n => z (φ n)) (hz.comp hφ.tendsto_atTop) hx
  obtain ⟨hp,he⟩ := extremal_limit h (fun n => z (φ n)) (hz.comp hφ.tendsto_atTop) hx
  obtain ⟨hd,hi⟩ := spectral e hu hn ρ hp
  rw [hd,hi] at he
  have ha := (diagonal_iff e hu hn _).mp (sharp_constant e h.positive hn h.rates).1
  refine ⟨ρ.p,hp,ρ.norm,he,?_,shape hu hn ht hp ρ.norm ha he hf⟩
  have hpos : 0 < loss u ρ.p := by
    refine sum_pos (fun a _ => ?_) univ_nonempty
    rw [log_div (hp a).ne' hu.ne']
    rcases lt_or_gt_of_ne (hf a) with hlt | hgt
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr (log_lt_log (hp a) hlt))
    exact mul_pos (sub_pos.mpr hgt) (sub_pos.mpr (log_lt_log hu hgt))
  have hd' : 0 ≤ entropy u ρ.p := hd ▸
    (sub_nonneg.mpr (tangent ρ ⟨e,fun _ => u,fun _ => hu.le,hn⟩ (fun _ => hu)))
  exact lt_of_le_of_ne hd' (by intro hh; rw [he,← hh,mul_zero] at hpos; exact lt_irrefl _ hpos)

end QuantumRelaxation.UniformReset
