/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.CutRare

/-!
# Sharp resampling thresholds for quantum cut exactness
The minimum uniform rate can exceed the minimum for an individual network.

## i. Overview
Fix a light mass u and its optimal binary coefficient t. Conditional resampling
at rate d gives a universal lower bound min(t, 1+d). Splitting the heavy mass
in dimension three proves this is the greatest lower bound. Uniform equilibrium
with a singleton light block already attains t at zero conditional rate.

## ii. Key results
* `worst_three` computes the exact infimum over three-site refinements.
* `universal_iff` characterizes exactness across all finite networks in the reset family.
* `uniform_counterexample` proves that no positive rate is necessary for every instance.

## iii. Table of contents
* A. Uniform guarantee
* B. Optimality in dimension three
* C. Individual networks

## iv. References
Uses the results in CutRare.
-/

@[expose] public section
noncomputable section
open Finset Real ReversibleFlow
namespace QuantumRelaxation.Cut
open UniformReset

variable {ι H : Type*} [Fintype ι] [Nontrivial ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {q : ι → ℝ} {s : ι → Bool} {m u d t y : ℝ}

/-! ## A. Uniform guarantee -/

/-- The cut supplies the upper bound and the paired row test gives the lower one. -/
lemma reset_sandwich (e : OrthonormalBasis ι ℂ H) (hq : ∀ i, 0 < q i)
    (hn : ∑ i, q i = 1) (hs : ∑ i ∈ side s true, q i = u)
    (hu : 0 < u) (hu' : u < 1/2) (hc : Contact u t y) (ht : t < 2) (hd : 0 ≤ d) :
    let r := localReset q s d
    IsGreatest (cutRates q r s u) t ∧ min t (1+d) ≤ optimum e q r ∧ optimum e q r ≤ t := by
  intro r
  obtain ⟨i,_,hi⟩ := exists_min_image univ q univ_nonempty
  have hf (j) : q i ≤ q j := hi j (mem_univ j)
  have hb := block_positive (reset_network (hq i) hf hn) hs hu (by linarith)
  have h := local_network (hq i) hf hn hb hd
  have hg := cut_greatest h hs hu hu' hc ht
  have he := quantum_cut_bound e h hs hu hu' hc ht
  rw [local_speed hn hs hu (by linarith),one_mul] at hg he
  refine ⟨hg,?_,he⟩
  refine pair_lower e h hs hu (by linarith) ?_ (local_pairs hq hn hb (min_le_right _ _))
    ?_ hg.1 (min_le_left _ _)
  · intro j k hjk
    rw [local_exit,local_exit,hjk]
  intro j
  rw [reset_total hn hb]
  exact min_le_right _ _

/-! ## B. Optimality in dimension three -/

variable (e : OrthonormalBasis (Fin 3) ℂ H)

/-- Keep the light mass fixed and vary the split of the heavy block. -/
def splitRate (u d v : ℝ) : ℝ :=
  optimum e (threeWeights u v) (localReset (threeWeights u v) light d)

lemma split_bounds (hu : 0 < u) (hu' : u < 1/2) (hc : Contact u t y) (ht : t < 2)
    (hd : 0 ≤ d) {v : ℝ} (hv : v ∈ Set.Ioo (0:ℝ) (1-u)) :
    min t (1+d) ≤ splitRate e u d v ∧ splitRate e u d v ≤ t := by
  obtain ⟨hq,hn,hs,_⟩ := three_data hu hv.1 hv.2
  exact (reset_sandwich e hq hn hs hu hu' hc ht hd).2

/-- The worst-case rate over every positive split of the heavy block. -/
lemma worst_three (hu : 0 < u) (hu' : u < 1/2) (hc : Contact u t y) (ht : t < 2)
    (hd : 0 ≤ d) :
    IsGLB (splitRate e u d '' Set.Ioo (0:ℝ) (1-u)) (min t (1+d)) := by
  constructor
  · rintro _ ⟨v,hv,rfl⟩
    exact (split_bounds e hu hu' hc ht hd hv).1
  intro a ha
  apply le_min
  · have hv : (1/4:ℝ) ∈ Set.Ioo (0:ℝ) (1-u) := by constructor <;> linarith
    exact (ha ⟨_,hv,rfl⟩).trans (split_bounds e hu hu' hc ht hd hv).2
  by_contra! he
  have hh := (one_lt_div (by linarith : 0 < 1+d)).mpr he
  exact (rare_below e hu hu' hd he).not_ge
    (ha ⟨_,⟨(rare_range hh).1,(rare_range hh).2.trans (by linarith)⟩,rfl⟩)

lemma all_splits_iff (hu : 0 < u) (hu' : u < 1/2) (hc : Contact u t y) (ht : t < 2)
    (hd : 0 ≤ d) :
    (∀ v ∈ Set.Ioo (0:ℝ) (1-u), splitRate e u d v = t) ↔ t-1 ≤ d := by
  constructor
  · intro hall
    have hl : t ≤ min t (1+d) := by
      apply (worst_three e hu hu' hc ht hd).2
      rintro _ ⟨v,hv,rfl⟩
      exact (hall v hv).ge
    linarith [hl.trans (min_le_right t (1+d))]
  intro he v hv
  obtain ⟨hl,hr⟩ := split_bounds e hu hu' hc ht hd hv
  rw [min_eq_left (by linarith : t ≤ 1+d)] at hl
  exact le_antisymm hr hl

/-- Necessity already follows from qutrits. Sufficiency holds in any finite dimension. -/
lemma minimum_uniform (hu : 0 < u) (hu' : u < 1/2) (hc : Contact u t y) (ht : t < 2) :
    IsLeast {d : ℝ | 0 ≤ d ∧ ∀ v ∈ Set.Ioo (0:ℝ) (1-u), splitRate e u d v = t} (t-1) := by
  have hp := (sub_pos.mpr (contact_gt_one hu hc)).le
  exact ⟨⟨hp,(all_splits_iff e hu hu' hc ht hp).mpr le_rfl⟩,
    fun _ hd => (all_splits_iff e hu hu' hc ht hd.1).mp hd.2⟩

/-- The two-level cut captures the quantum optimum for every finite refinement. -/
def UniversalExact (u d : ℝ) : Prop :=
  ∀ (κ K : Type) [Fintype κ] [Nontrivial κ] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (f : OrthonormalBasis κ ℂ K) (w : κ → ℝ) (b : κ → Bool),
    (∀ i, 0 < w i) → ∑ i, w i = 1 → ∑ i ∈ side b true, w i = u →
      IsGreatest (cutRates w (localReset w b d) b u) (optimum f w (localReset w b d))

lemma universal_iff (hu : 0 < u) (hu' : u < 1/2) (hc : Contact u t y) (ht : t < 2)
    (hd : 0 ≤ d) : UniversalExact u d ↔ t-1 ≤ d := by
  constructor
  · intro hall
    let f := EuclideanSpace.basisFun (Fin 3) ℂ
    apply (all_splits_iff f hu hu' hc ht hd).mp
    intro v hv
    obtain ⟨hq,hn,hs,_⟩ := three_data hu hv.1 hv.2
    exact (hall _ _ f _ light hq hn hs).unique (reset_sandwich f hq hn hs hu hu' hc ht hd).1
  intro he κ K _ _ _ _ f w b hq hn hs
  obtain ⟨hg,hl,hr⟩ := reset_sandwich f hq hn hs hu hu' hc ht hd
  rw [min_eq_left (by linarith : t ≤ 1+d)] at hl
  rw [le_antisymm hr hl]
  exact hg

/-! ## C. Individual networks -/

/-- A uniform singleton cut attains the full rate with no extra resampling. -/
lemma uniform_zero (f : OrthonormalBasis ι ℂ H) (hu : 0 < u) (hu' : u < 1/2)
    (hn : ∑ _i : ι, u = 1) (hd : 2 < Fintype.card ι)
    (hs : ∑ _i ∈ side s true, u = u) (hc : Contact u t y) (ht : t < 2) :
    let q := fun _ : ι => u
    let r := localReset q s 0
    IsGreatest (cutRates q r s u) t ∧ optimum f q r = t := by
  intro q r
  refine ⟨(reset_sandwich f (fun _ => hu) hn hs hu hu' hc ht le_rfl).1,?_⟩
  have hr : r = refresh q := by funext i j; simp [r,localReset,refresh]
  rw [hr]
  exact (rate_of_contact f hu hn hd hc).symm

/-- The same cut mass admits a zero-rate optimum and a strict failure at zero. -/
lemma uniform_counterexample :
    ∃ t y : ℝ, Contact (1/3) t y ∧ t < 2 ∧ 0 < t-1 ∧
      IsLeast {d : ℝ | 0 ≤ d ∧ splitRate e (1/3) d (1/3) = t} 0 ∧
      IsLeast {d : ℝ | 0 ≤ d ∧ ∀ v ∈ Set.Ioo (0:ℝ) (1-1/3),
        splitRate e (1/3) d v = t} (t-1) ∧
      ∃ v ∈ Set.Ioo (0:ℝ) (1-1/3), splitRate e (1/3) 0 v < t := by
  have hu : (0:ℝ) < 1/3 := by norm_num
  have hv : (1/3:ℝ) < 1/2 := by norm_num
  obtain ⟨t,y,hc,_,ht⟩ := biased_contact hu hv
  have hp := contact_gt_one hu hc
  refine ⟨t,y,hc,ht,sub_pos.mpr hp,⟨⟨le_rfl,?_⟩,fun _ h => h.1⟩,
    minimum_uniform e hu hv hc ht,?_⟩
  · have hw : threeWeights (1/3) (1/3) = fun _ => 1/3 := by
      funext i
      fin_cases i <;> norm_num [threeWeights]
    unfold splitRate
    rw [hw]
    exact (uniform_zero e hu hv (by norm_num [Fin.sum_univ_succ]) (by decide)
      (s := light) (by norm_num [side,light]; decide) hc ht).2
  have hlt : 1+(0:ℝ) < t := by linarith
  obtain ⟨hl,hr⟩ := rare_range ((one_lt_div (by norm_num : (0:ℝ) < 1+0)).mpr hlt)
  exact ⟨_,⟨hl,hr.trans (by norm_num)⟩,
    rare_below e hu hv le_rfl hlt⟩

end QuantumRelaxation.Cut
