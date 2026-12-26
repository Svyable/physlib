/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.ResetHierarchy

/-!
# Adaptive search for minimum-width rational counterexamples

## i. Overview

For nonuniform equilibrium one must match the eigenvalues to the stationary
weights before counting changes. Search all matchings and all grid levels
up to a supplied depth. Return the least width and the witnesses attaining
it. The sentinel one above the dimension means no failure has been seen.

## ii. Key results

- `best_antitone` and `stabilizes` prove convergence to an attained minimum.
- `search_complete` detects exactly the invalid rates on reversible networks.
- `never_rejects` identifies the sentinel case.

## iii. Table of contents

- A. Executable search
- B. Stability
- C. Completeness
- D. Reset calibration

## iv. References

Uses the exact rational grid comparison in ExactEntropyTest.
-/

@[expose] public section
open Finset Filter
namespace QuantumRelaxation.Grid
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## A. Executable search -/

/-- A permutation matches spectral labels to stationary labels. -/
abbrev Matched (ι : Type*) := Code ι × Equiv.Perm ι

/-- Count changes under the proposed matching. -/
def mismatch (q : ι → ℚ) (w : Matched ι) :=
  (univ.filter fun i => probability w.1 i ≠ q (w.2 i)).card

/-- All rejecting probes up through the specified depth, with their matchings. -/
def failures (q : ι → ℚ) (r : ι → ι → ℚ) (t : ℚ) (n : ℕ) :=
  (((range (n+1)).biUnion (tests ι)).filter fun c => passes q r t c = false) ×ˢ
    (univ : Finset (Equiv.Perm ι))

/-- Possible widths with a default strictly exceeding the dimension. -/
def widths (q : ι → ℚ) (r : ι → ι → ℚ) (t : ℚ) (n : ℕ) :=
  insert (Fintype.card ι + 1) ((failures q r t n).image (mismatch q))

/-- Best width yet seen. -/
def best (q : ι → ℚ) (r : ι → ι → ℚ) (t : ℚ) (n : ℕ) :=
  (widths q r t n).min' (by exact ⟨_,mem_insert_self _ _⟩)

/-- Return all minimizing probe and matching pairs at this depth. -/
def winners (q : ι → ℚ) (r : ι → ι → ℚ) (t : ℚ) (n : ℕ) :=
  (failures q r t n).filter fun w => mismatch q w = best q r t n

variable {q : ι → ℚ} {r : ι → ι → ℚ} {t : ℚ} {m n k : ℕ}

lemma failure_iff {w : Matched ι} :
    w ∈ failures q r t n ↔
      (∃ j ≤ n, w.1 ∈ tests ι j) ∧ passes q r t w.1 = false := by
  simp [failures]

lemma best_le_iff (hk : k ≤ Fintype.card ι) :
    best q r t n ≤ k ↔ ∃ w ∈ failures q r t n, mismatch q w ≤ k := by
  constructor
  · intro h
    have hh : best q r t n ∈ widths q r t n := min'_mem _ _
    rcases mem_insert.mp hh with he | hm
    · omega
    obtain ⟨w,hw,he⟩ := mem_image.mp hm
    exact ⟨w,hw,he.trans_le h⟩
  rintro ⟨w,hw,h⟩
  exact le_trans (min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ hw))) h

lemma winners_iff :
    (winners q r t n).Nonempty ↔ best q r t n ≤ Fintype.card ι := by
  constructor
  · rintro ⟨w,hw⟩
    rw [← (mem_filter.mp hw).2]
    exact card_le_univ _
  intro h
  obtain ⟨w,hw,hle⟩ := (best_le_iff h).mp le_rfl
  have hm : best q r t n ≤ mismatch q w :=
    (best_le_iff (card_le_univ _)).mpr ⟨w,hw,le_rfl⟩
  exact ⟨w,mem_filter.mpr ⟨hw,le_antisymm hle hm⟩⟩

/-! ## B. Stability -/

lemma best_antitone (q : ι → ℚ) (r : ι → ι → ℚ) (t : ℚ) :
    Antitone (best q r t) := by
  intro i j hij
  have hs : failures q r t i ⊆ failures q r t j := by
    intro w hw
    obtain ⟨⟨a,ha,hm⟩,hf⟩ := failure_iff.mp hw
    exact failure_iff.mpr ⟨⟨a,ha.trans hij,hm⟩,hf⟩
  have hw : widths q r t i ⊆ widths q r t j :=
    insert_subset_insert _ (image_subset_image hs)
  exact min'_le _ _ (hw (min'_mem _ _))

/-- Stabilization is existential. A plateau alone is not a stopping rule. -/
lemma stabilizes (q : ι → ℚ) (r : ι → ι → ℚ) (t : ℚ) :
    ∃ N, ∀ n ≥ N, best q r t n = best q r t N ∧
      ∀ j, ∀ w ∈ failures q r t j, best q r t n ≤ mismatch q w := by
  classical
  have h : ∃ v, ∃ j, best q r t j = v := ⟨_,0,rfl⟩
  obtain ⟨N,hN⟩ := Nat.find_spec h
  have hl (j) : best q r t N ≤ best q r t j := by
    rw [hN]
    exact Nat.find_min' h ⟨j,rfl⟩
  refine ⟨N,fun n hn => ?_⟩
  have he := le_antisymm (best_antitone q r t hn) (hl n)
  refine ⟨he,fun j w hw => ?_⟩
  rw [he]
  exact (hl j).trans ((best_le_iff (card_le_univ _)).mpr ⟨w,hw,le_rfl⟩)

/-! ## C. Completeness -/

variable [Nontrivial ι] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : OrthonormalBasis ι ℂ H)

lemma search_complete (hq : ∀ i, 0 < q i) (hn : ∑ i, q i = 1)
    (hr : ∀ i j, 0 ≤ r i j) (hb : ∀ i j, q i * r i j = q j * r j i) (t : ℚ) :
    (∃ n, (winners q r t n).Nonempty) ↔
      optimum e (fun i => q i) (fun i j => r i j) < t := by
  rw [← refutation_iff e q r hq hn hr hb t]
  constructor
  · rintro ⟨n,w,hw⟩
    obtain ⟨⟨j,_,hj⟩,hf⟩ := failure_iff.mp (mem_filter.mp hw).1
    refine ⟨j,?_⟩
    rw [← Bool.not_eq_true,level,decide_eq_true_eq]
    intro h
    exact Bool.false_ne_true (hf.symm.trans (h _ hj))
  rintro ⟨n,hn'⟩
  rw [← Bool.not_eq_true,level,decide_eq_true_eq] at hn'
  obtain ⟨c,hc⟩ := not_forall.mp hn'
  obtain ⟨hm,hf⟩ := not_imp.mp hc
  rw [Bool.not_eq_true] at hf
  refine ⟨n,winners_iff.mpr ((best_le_iff le_rfl).mpr ?_)⟩
  exact ⟨(c,Equiv.refl ι),failure_iff.mpr ⟨⟨n,le_rfl,hm⟩,hf⟩,card_le_univ _⟩

lemma never_rejects (hq : ∀ i, 0 < q i) (hn : ∑ i, q i = 1)
    (hr : ∀ i j, 0 ≤ r i j) (hb : ∀ i j, q i * r i j = q j * r j i) (t : ℚ) :
    (∀ n, best q r t n = Fintype.card ι + 1) ↔
      (t : ℝ) ≤ optimum e (fun i => q i) (fun i j => r i j) := by
  rw [← not_lt,← search_complete e hq hn hr hb t,not_exists]
  simp only [winners_iff]
  refine forall_congr' fun n => ?_
  have hh : best q r t n ≤ Fintype.card ι + 1 := min'_le _ _ (mem_insert_self _ _)
  omega


/-! ## D. Reset calibration -/

open UniformReset

include e in
lemma budget_iff (hk : k ≤ Fintype.card ι) (t : ℚ) :
    (∃ n, best (base ι) (fun _ => base ι) t n ≤ k) ↔ ¬ Profile ι k t := by
  constructor
  · rintro ⟨n,hn⟩ hp
    obtain ⟨w,hw,hm⟩ := (best_le_iff hk).mp hn
    have hf := (failure_iff.mp hw).2
    exact Bool.false_ne_true (hf.symm.trans (hp w.1 hm))
  intro hh
  unfold Profile at hh
  obtain ⟨c,hc⟩ := not_forall.mp hh
  obtain ⟨hw,hf⟩ := not_imp.mp hc
  let d : Code ι := ([],c.2)
  have hd : passes (base ι) (fun _ => base ι) t d = false := by
    rw [← Bool.not_eq_true,scalar_pass e]
    rw [scalar_pass e] at hf
    exact hf
  obtain ⟨n,hn⟩ := (exhausts d (by simp [d])).exists
  refine ⟨n,(best_le_iff hk).mpr ⟨(d,Equiv.refl ι),?_,hw⟩⟩
  exact failure_iff.mpr ⟨⟨n,le_rfl,hn⟩,hd⟩

variable {κ K : Type*} [Fintype κ] [Nontrivial κ]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K]

include e in
/-- The exact rate at which a search can first succeed with this width budget. -/
lemma search_threshold (f : OrthonormalBasis κ ℂ K)
    (hk : Fintype.card κ ≤ Fintype.card ι) (t : ℚ) :
    (∃ n, best (base ι) (fun _ => base ι) t n ≤ Fintype.card κ) ↔
      UniformReset.constant f < (t : ℝ) := by
  rw [budget_iff e hk,width_threshold e f hk,not_le]

include e in
/-- Every intermediate width occurs at a rational query. The eventual answer
is exactly the larger of the two consecutive dimensions. -/
lemma consecutive {J L : Type*} [Fintype J] [Nontrivial J]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (f : OrthonormalBasis κ ℂ K) (g : OrthonormalBasis J ℂ L)
    (hk : Fintype.card κ ≤ Fintype.card ι) (hj : Fintype.card J + 1 = Fintype.card κ) :
    ∃ t : ℚ, ∀ᶠ n in atTop,
      best (base ι) (fun _ => base ι) t n = Fintype.card κ := by
  obtain ⟨a,ha,hb⟩ := exists_rat_btwn (strict_dimension f g (by omega))
  obtain ⟨n,hn⟩ := (search_threshold e f hk a).mpr ha
  refine ⟨a,?_⟩
  filter_upwards [eventually_ge_atTop n] with j hjn
  have hu := (best_antitone (base ι) (fun _ => base ι) a hjn).trans hn
  have hl : ¬ best (base ι) (fun _ => base ι) a j ≤ Fintype.card J :=
    fun h => hb.not_ge ((search_threshold e g (by omega) a).mp ⟨j,h⟩).le
  omega

end QuantumRelaxation.Grid
