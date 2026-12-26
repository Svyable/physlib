/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.AdaptiveWidth
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.EntropyProbe

/-!
# Effective stopping for spectral probes

A rational word can be tested directly. Its height bounds the depth at which
the exhaustive search must do at least as well. For a uniform qubit the
adaptive probe gives a cutoff computed from the input even at equality.
-/

@[expose] public section
open Finset
namespace QuantumRelaxation.Grid
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Size in the signed numerator and shifted denominator alphabet. -/
def digitHeight (x : ℚ) := max (max x.num.toNat (-x.num).toNat) (x.den - 1)

/-- Bound both coordinates of every entry and the phase. -/
def gateHeight (g : Gate ι) :=
  max (univ.sup fun i => max (digitHeight (g.1 i).1) (digitHeight (g.1 i).2))
    (digitHeight g.2)

/-- Largest gate height in a word. -/
def wordHeight : List (Gate ι) → ℕ
  | [] => 0
  | a :: w => max (gateHeight a) (wordHeight w)

/-- Depth sufficient to include this code if its word fits the dimension. -/
def probeHeight (c : Code ι) :=
  max (wordHeight c.1) (univ.sup fun i => digitHeight (c.2 i))

lemma digit_mem (x : ℚ) {n : ℕ} (h : digitHeight x ≤ n) : x ∈ alphabet n := by
  obtain ⟨⟨ha,hb⟩,hd⟩ := (show (x.num.toNat ≤ n ∧ (-x.num).toNat ≤ n) ∧
    x.den - 1 ≤ n by simpa only [digitHeight,max_le_iff] using h)
  let a := x.num.toNat
  let b := (-x.num).toNat
  let d := x.den - 1
  refine mem_image.mpr ⟨(a,b,d),?_,?_⟩
  · simp only [mem_product,mem_range]
    exact ⟨Nat.lt_succ_of_le ha,Nat.lt_succ_of_le hb,Nat.lt_succ_of_le hd⟩
  have hnum : (a : ℤ) - b = x.num := by unfold a b; omega
  have hden : d + 1 = x.den := Nat.sub_add_cancel x.den_pos
  have he : (a : ℚ) - b = x.num := by exact_mod_cast hnum
  change ((a : ℚ) - b) / (d + 1) = x
  rw [he, ← Nat.cast_add_one, hden, Rat.num_div_den]

lemma gate_mem (g : Gate ι) {n : ℕ} (h : gateHeight g ≤ n) : g ∈ gates ι n := by
  simp only [gateHeight,max_le_iff,Finset.sup_le_iff,mem_univ,true_implies] at h
  simp only [gates,mem_product,Fintype.mem_piFinset]
  exact ⟨fun i => ⟨digit_mem _ (h.1 i).1,digit_mem _ (h.1 i).2⟩,digit_mem _ h.2⟩

lemma word_mem (w : List (Gate ι)) {n k : ℕ} (hl : w.length ≤ k)
    (h : wordHeight w ≤ n) : w ∈ words (gates ι n) k := by
  induction k generalizing w with
  | zero => simp_all [words]
  | succ k ih =>
    cases w with
    | nil => simp [words]
    | cons a w =>
      obtain ⟨ha,hw⟩ := max_le_iff.mp (show max (gateHeight a) (wordHeight w) ≤ n from h)
      exact mem_insert_of_mem (mem_image.mpr ⟨(a,w),mem_product.mpr
        ⟨gate_mem _ ha,ih w (Nat.le_of_succ_le_succ hl) hw⟩,rfl⟩)

lemma mem_at_height (c : Code ι) {n : ℕ} (hl : c.1.length ≤ Fintype.card ι)
    (h : probeHeight c ≤ n) : c ∈ tests ι n := by
  simp only [probeHeight,max_le_iff,Finset.sup_le_iff,mem_univ,true_implies] at h
  simp only [tests,mem_product,Fintype.mem_piFinset]
  exact ⟨word_mem _ hl h.1,fun i => digit_mem _ (h.2 i)⟩

lemma best_by_height {q : ι → ℚ} {r : ι → ι → ℚ} {t : ℚ} (w : Matched ι)
    (hl : w.1.1.length ≤ Fintype.card ι) (hf : passes q r t w.1 = false)
    {n : ℕ} (h : probeHeight w.1 ≤ n) : best q r t n ≤ mismatch q w := by
  exact (best_le_iff (card_le_univ _)).mpr
    ⟨w,failure_iff.mpr ⟨⟨n,le_rfl,mem_at_height _ hl h⟩,hf⟩,le_rfl⟩

open Blindness
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma qubit_cutoff (e : OrthonormalBasis (Fin 2) ℂ H)
    {a b c : ℚ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (t : ℚ)
    {n : ℕ} (h : probeHeight (probe a b c t) ≤ n) :
    level Blindness.mass (matrix a b c) t n = true ↔
      ∀ j, level Blindness.mass (matrix a b c) t j = true := by
  refine ⟨fun hn => (probe_iff e ha hb hc t).mp ?_,fun hh => hh n⟩
  rw [level,decide_eq_true_eq] at hn
  apply hn
  apply mem_at_height _ _ h
  simp only [probe,basisWord]
  split <;> simp

end QuantumRelaxation.Grid
