/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.RationalFrames

/-!
# Executable finite test families for quantum entropy decay

The test codes are generated using only integers, rationals and finite sets.

## i. Overview

Enumerate rational mass vectors and bounded words of unitary updates. The
reference distribution and jump rates are absent from the enumeration.
The semantics normalizes the masses and applies the word to the energy basis.

## ii. Key results

- `tests` enumerates the finite family at a given height.
- `complete_tests` detects every violation of an entropy inequality.
- `uniform_tests` gives eventual simultaneous coverage over all rates.

## iii. Table of contents

- A. Enumeration
- B. Interpretation
- C. Completeness

## iv. References

The error convention agrees with the finite lower covers in OptimalEntropy.
-/

@[expose] public section
open Finset Filter Topology
namespace QuantumRelaxation.Grid

/-! ## A. Enumeration -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A spectral word and unnormalized masses. -/
abbrev Code (ι : Type*) := List (Gate ι) × (ι → ℚ)

/-- Finite rational alphabet. Both numerator signs are included. -/
def alphabet (n : ℕ) : Finset ℚ :=
  ((range (n+1)) ×ˢ (range (n+1)) ×ˢ (range (n+1))).image
    (fun p => ((p.1 : ℚ) - p.2.1) / (p.2.2 + 1))

/-- All vectors and phase parameters from the alphabet. -/
def gates (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) : Finset (Gate ι) :=
  Fintype.piFinset (fun _ => alphabet n ×ˢ alphabet n) ×ˢ alphabet n

/-- All words of length at most k over the given alphabet. -/
def words (s : Finset (Gate ι)) : ℕ → Finset (List (Gate ι))
  | 0 => {[]}
  | k+1 => insert [] ((s ×ˢ words s k).image (fun p => p.1 :: p.2))

/-- Enumerate tests at height n. The maximum word length is the dimension. -/
def tests (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) : Finset (Code ι) :=
  words (gates ι n) (Fintype.card ι) ×ˢ Fintype.piFinset (fun _ => alphabet n)

/-- Replace nonpositive inputs by a unit mass. -/
def positive (x : ℚ) := if 0 < x then x else 1

private lemma alphabet_exhausts (x : ℚ) : ∀ᶠ n in atTop, x ∈ alphabet n := by
  let a := x.num.toNat
  let b := (-x.num).toNat
  let d := x.den - 1
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop b, eventually_ge_atTop d]
    with n ha hb hd
  refine mem_image.mpr ⟨(a,b,d),?_,?_⟩
  · simp only [mem_product,mem_range]
    exact ⟨Nat.lt_succ_of_le ha,Nat.lt_succ_of_le hb,Nat.lt_succ_of_le hd⟩
  have hnum : (a : ℤ) - b = x.num := by unfold a b; omega
  have hden : d + 1 = x.den := Nat.sub_add_cancel x.den_pos
  have he : (a : ℚ) - b = x.num := by exact_mod_cast hnum
  change ((a : ℚ) - b) / (d + 1) = x
  rw [he, ← Nat.cast_add_one, hden, Rat.num_div_den]

private lemma gate_exhausts (g : Gate ι) : ∀ᶠ n in atTop, g ∈ gates ι n := by
  simp only [gates,mem_product,Fintype.mem_piFinset]
  exact (eventually_all.mpr fun i => (alphabet_exhausts (g.1 i).1).and
    (alphabet_exhausts (g.1 i).2)).and (alphabet_exhausts g.2)

private lemma word_exhausts (w : List (Gate ι)) (k : ℕ) (hk : w.length ≤ k) :
    ∀ᶠ n in atTop, w ∈ words (gates ι n) k := by
  induction k generalizing w with
  | zero => simp_all [words]
  | succ k ih =>
    cases w with
    | nil => simp [words]
    | cons a w =>
      filter_upwards [gate_exhausts a, ih w (Nat.le_of_succ_le_succ hk)] with n ha hw
      exact mem_insert_of_mem (mem_image.mpr ⟨(a,w),mem_product.mpr ⟨ha,hw⟩,rfl⟩)

lemma exhausts (c : Code ι) (hl : c.1.length ≤ Fintype.card ι) :
    ∀ᶠ n in atTop, c ∈ tests ι n := by
  simp only [tests,mem_product,Fintype.mem_piFinset]
  exact (word_exhausts c.1 _ hl).and (eventually_all.mpr fun i => alphabet_exhausts (c.2 i))

/-! ## B. Interpretation -/

noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : OrthonormalBasis ι ℂ H) [Nonempty ι]

lemma positive_cast (x : ℚ) : 0 < (positive x : ℝ) := by
  unfold positive
  split
  · exact_mod_cast ‹0 < x›
  · norm_num

/-- Every generated word represents a faithful density. -/
def state (c : Code ι) : Density ι H where
  basis := frame e c.1
  p i := (positive (c.2 i) : ℝ) / ∑ j, (positive (c.2 j) : ℝ)
  pos i := div_nonneg (positive_cast _).le (sum_nonneg fun _ _ => (positive_cast _).le)
  norm := by
    rw [← sum_div, div_self (sum_pos (fun _ _ => positive_cast _) univ_nonempty).ne']

omit [DecidableEq ι] in
lemma state_pos (c : Code ι) (i : ι) : 0 < (state e c).p i :=
  div_pos (positive_cast _) (sum_pos (fun _ _ => positive_cast _) univ_nonempty)

omit [DecidableEq ι] in
lemma approximate_state (ρ : Density ι H) (hp : ∀ i, 0 < ρ.p i) :
    ∃ c : ℕ → Code ι, (∀ n, (c n).1.length ≤ Fintype.card ι) ∧
      Resolves (fun n => state e (c n)) ρ := by
  obtain ⟨w,hw,hf⟩ := approximate_frame e ρ.basis
  choose p ht using fun i => rationals (ρ.p i)
  have hu (i) : Tendsto (fun n => (positive (p i n) : ℝ)) atTop (𝓝 (ρ.p i)) := by
    refine (ht i).congr' ?_
    filter_upwards [(ht i).eventually (lt_mem_nhds (hp i))] with n hn
    simp [positive,show 0 < p i n by exact_mod_cast hn]
  have hs := tendsto_finsetSum univ fun i _ => hu i
  rw [ρ.norm] at hs
  refine ⟨fun n => (w n,fun i => p i n),hw,hf,fun i => ?_⟩
  simpa only [div_one] using! (hu i).div hs one_ne_zero

/-! ## C. Completeness -/

variable {q : ι → ℝ} {r : ι → ι → ℝ}

/-- Testing all finite levels is equivalent to testing all faithful density matrices. -/
lemma complete_tests (hq : ∀ i, 0 < q i) (a : ℝ) :
    Admissible e q r a ↔ ∀ n, ∀ c ∈ tests ι n,
      a * relative e (state e c) q ≤ dissipation e (state e c) q r := by
  refine ⟨fun h _ c _ => h _ (state_pos e c), fun h ρ hp => ?_⟩
  obtain ⟨c,hl,hx⟩ := approximate_state e ρ hp
  refine le_of_tendsto_of_tendsto ((entropy_limit hx).const_mul a)
    (dissipation_limit hx hq hp) (Eventually.of_forall fun n => ?_)
  obtain ⟨k,hk⟩ := (exhausts (c n) (hl n)).exists
  exact h k _ hk

private lemma cover_point (hq : ∀ i, 0 < q i) (x : Trial e q) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∃ c ∈ tests ι n, ∃ y : Trial e q, y.val = state e c ∧
      ∀ r : ι → ι → ℝ, (∀ i j, 0 ≤ r i j) → score r y ≤ score r x + δ * budget r := by
  obtain ⟨c,hl,hx⟩ := approximate_state e x.val x.property.1
  let unit := fun (k : ι × ι) i j => if (i,j) = k then (1 : ℝ) else 0
  have he (z : Trial e q) (k : ι × ι) : cost z k =
      dissipation e z.val q (unit k) / relative e z.val q := by
    unfold cost unit
    congr 2
    funext i j
    split <;> simp [*]
  have ht (k) : Tendsto (fun n => dissipation e (state e (c n)) q (unit k) /
      relative e (state e (c n)) q) atTop (𝓝 (cost x k)) := by
    rw [he]
    exact (dissipation_limit (e := e) (r := unit k) hx hq x.property.1).div (entropy_limit hx) x.property.2.ne'
  have ha := (entropy_limit (e := e) (q := q) hx).eventually (lt_mem_nhds x.property.2)
  have hb := eventually_all.mpr fun k => (ht k).eventually
    (gt_mem_nhds (lt_add_of_pos_right (cost x k) hd))
  obtain ⟨m,hm,hb'⟩ := (ha.and hb).exists
  let y : Trial e q := ⟨state e (c m),state_pos e _,hm⟩
  filter_upwards [exhausts (c m) (hl m)] with n hn
  refine ⟨c m,hn,y,rfl,fun r hr => ?_⟩
  rw [score_sum,score_sum,budget,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  have hk : cost y k ≤ cost x k + δ := by rw [he y]; exact (hb' k).le
  simpa only [mul_add,mul_comm δ] using mul_le_mul_of_nonneg_left hk (hr k.1 k.2)

/-- The executable levels eventually achieve any specified error simultaneously
for all nonnegative rate matrices. No computable stopping index is asserted. -/
lemma uniform_tests (hq : ∀ i, 0 < q i) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ x : Trial e q, ∃ c ∈ tests ι n, ∃ y : Trial e q,
      y.val = state e c ∧ ∀ r : ι → ι → ℝ, (∀ i j, 0 ≤ r i j) →
        score r y ≤ score r x + δ * budget r := by
  obtain ⟨s,hs⟩ := finite_tests e hq (half_pos hd)
  have he := eventually_all.mpr fun z : s => cover_point e hq z.val (half_pos hd)
  filter_upwards [he] with n hn
  intro x
  obtain ⟨z,hz,ht⟩ := hs x
  obtain ⟨c,hc,y,hy,hl⟩ := hn ⟨z,hz⟩
  refine ⟨c,hc,y,hy,fun r hr => ?_⟩
  exact (hl r hr).trans (by linarith [ht r hr])

end
end QuantumRelaxation.Grid
