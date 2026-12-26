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
  simp [failures,Nat.lt_succ_iff]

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
    insert_subset_insert (image_subset_image hs)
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

end QuantumRelaxation.Grid
