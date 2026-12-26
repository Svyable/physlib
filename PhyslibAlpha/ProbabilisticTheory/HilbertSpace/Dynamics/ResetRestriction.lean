/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.ResetRay

/-!
# Reset tests restricted to a prescribed width

## i. Overview

Use likelihood ratios relative to the uniform distribution. Equilibrium
entries then contribute zero to both the normalization constraint and
the slack, independently of the ambient dimension.

## ii. Key results

- `profile_iff` translates rational tests to a centered scalar sum.
- `restrict_profile` and `pad_profile` transfer the sum in both directions.

## iii. Table of contents

- A. Likelihood ratios
- B. Changing the ambient space

## iv. References

Uses the spectral formula in ResetSpectrum.
-/

@[expose] public section
open Finset
namespace QuantumRelaxation.UniformReset
open Grid
variable {ι κ H : Type*} [Fintype ι] [Fintype κ]

/-! ## A. Likelihood ratios -/

/-- Mean-one positive likelihood ratios. -/
def Valid (x : ι → ℚ) := (∀ i, 0 < x i) ∧ ∑ i, (x i - 1) = 0

/-- Scalar slack, with normalization factors removed. -/
noncomputable def testSum (t : ℚ) (x : ι → ℚ) := ∑ i, term 1 t (x i)

/-- Number of entries differing from the mean. -/
def changed (x : ι → ℚ) := (univ.filter fun i => x i ≠ 1).card

/-- Rational ratios of normalized eigenvalues to equilibrium. -/
def ratios (c : Code ι) (i : ι) := probability c i * Fintype.card ι

/-- A fixed rate passes the width budget. -/
def Profile (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) (t : ℚ) :=
  ∀ c : Code ι, width c ≤ k → passes (base ι) (fun _ => base ι) t c = true

lemma ratio_valid [Nonempty ι] (c : Code ι) : Valid (ratios c) := by
  have hp (j) : 0 < positive (c.2 j) := by unfold positive; split <;> first | assumption | norm_num
  have hd := sum_pos (fun j _ => hp j) univ_nonempty
  have hs : ∑ i, probability c i = 1 := by
    simp only [probability,← sum_div,div_self hd.ne']
  constructor
  · intro i
    exact mul_pos (div_pos (hp i) hd) (by positivity)
  simp [ratios,sum_sub_distrib,← sum_mul,hs]

lemma realize_ratios [Nonempty ι] {x : ι → ℚ} (hx : Valid x) :
    ratios ([],x) = x := by
  have hn := hx.2
  simp [sum_sub_distrib,sub_eq_zero] at hn
  funext i
  have h : (Fintype.card ι : ℚ) ≠ 0 := by positivity
  simp only [ratios,probability,positive,hx.1,↓reduceIte,hn,div_mul_cancel₀ _ h]

lemma changed_eq [Nonempty ι] (c : Code ι) : changed (ratios c) = width c := by
  have hn : (Fintype.card ι : ℚ) ≠ 0 := by positivity
  unfold changed width
  congr 1
  ext i
  rw [mem_filter,mem_filter]
  simp only [ratios,base,ne_eq,eq_div_iff hn]

variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma scalar_pass [DecidableEq ι] [Nonempty ι] (e : OrthonormalBasis ι ℂ H)
    (c : Code ι) (t : ℚ) :
    passes (base ι) (fun _ => base ι) t c = true ↔ 0 ≤ testSum t (ratios c) := by
  let u : ℝ := 1 / Fintype.card ι
  have hu : 0 < u := by unfold u; positivity
  have hb (i j : ι) : base ι i * base ι j = base ι j * base ι i := mul_comm _ _
  have hh : (fun i => (base ι i : ℝ)) = (fun _ : ι => u) := by
    funext i
    simp [base,u]
  rw [passes_iff e _ _ _ _ base_pos hb,hh]
  change (t : ℝ) * relative e (state e c) (fun _ => u) ≤
    dissipation e (state e c) (fun _ => u) (refresh fun _ => u) ↔ _
  obtain ⟨hd,hi⟩ := spectral e hu base_norm _ (state_pos e c)
  rw [hd,hi,← sub_nonneg,← slack_sum]
  have he : ∑ i, term u t ((state e c).p i) = u * testSum t (ratios c) := by
    rw [testSum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hp : (state e c).p i = u * (ratios c i : ℝ) := by
      rw [← probability_correct e]
      unfold ratios u
      push_cast
      field_simp
    rw [hp,term,term,mul_div_cancel_left₀ _ hu.ne',div_one]
    ring
  rw [he,mul_nonneg_iff_of_pos_left hu]

lemma profile_iff [DecidableEq ι] [Nonempty ι] (e : OrthonormalBasis ι ℂ H)
    (k : ℕ) (t : ℚ) :
    Profile ι k t ↔ ∀ x : ι → ℚ, Valid x → changed x ≤ k → 0 ≤ testSum t x := by
  constructor
  · intro h x hx hk
    have he := realize_ratios hx
    rw [← he]
    apply (scalar_pass e _ _).mp
    apply h
    rwa [← changed_eq,he]
  intro h c hc
  exact (scalar_pass e c t).mpr (h _ (ratio_valid c) ((changed_eq c).trans_le hc))

/-! ## B. Changing the ambient space -/

private lemma transport {M : Type*} [AddCommMonoid M] {s : Finset ι} (f : κ ≃ ↥s)
    {x : ι → ℚ} (hx : ∀ i ∉ s, x i = 1) (g : ℚ → M) (hg : g 1 = 0) :
    ∑ i, g (x i) = ∑ j, g (x (f j)) := by
  rw [← sum_subset (subset_univ s) (fun i _ hi => by rw [hx i hi,hg])]
  exact (sum_attach s (fun i => g (x i))).symm.trans
    (Equiv.sum_comp f (fun i => g (x i.val))).symm

lemma restrict_profile {s : Finset ι} (f : κ ≃ ↥s) {x : ι → ℚ} (hv : Valid x)
    (hx : ∀ i ∉ s, x i = 1) (t : ℚ) :
    Valid (fun j => x (f j)) ∧ testSum t x = testSum t (fun j => x (f j)) := by
  refine ⟨⟨fun j => hv.1 _,?_⟩,?_⟩
  · exact (transport f hx (fun z => z-1) (sub_self _)).symm.trans hv.2
  exact transport f hx (fun z => term 1 t z) (by simp [term])

lemma pad_profile {s : Finset ι} (f : κ ≃ ↥s) {y : κ → ℚ} (hy : Valid y) (t : ℚ) :
    ∃ x : ι → ℚ, Valid x ∧ changed x ≤ s.card ∧ testSum t x = testSum t y := by
  classical
  let x := fun i => if h : i ∈ s then y (f.symm ⟨i,h⟩) else 1
  have hx (i) (hi : i ∉ s) : x i = 1 := by simp [x,hi]
  have he : (fun j => x (f j)) = y := by
    funext j
    simp [x]
  have hv : Valid x := by
    constructor
    · intro i
      unfold x
      split
      · exact hy.1 _
      exact one_pos
    have hh := transport f hx (fun z => z-1) (sub_self _)
    have hv := hy.2
    rw [← he] at hv
    exact hh.trans hv
  refine ⟨x,hv,card_le_card ?_,?_⟩
  · intro i hi
    exact Classical.byContradiction fun h => (mem_filter.mp hi).2 (hx i h)
  exact (restrict_profile f hv hx t).2.trans (congrArg (testSum t) he)

end QuantumRelaxation.UniformReset
