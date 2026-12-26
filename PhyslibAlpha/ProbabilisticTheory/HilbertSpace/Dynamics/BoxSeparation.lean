/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.ActiveBoxes

/-!
# Rational exclusion witnesses for active boxes

Any reversible auxiliary matrix supported on the active jumps can
separate an open box by a weighted sum. Different boxes may use
different matrices. A failed search for a separator is inconclusive.
-/

@[expose] public section
open Finset
namespace QuantumRelaxation.Grid
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

def separates (q : ι → ℚ) (r : ι → ι → ℚ) (δ : ℚ) (z : Cell ι)
    (s : ι → ι → ℚ) :=
  decide ((∀ i j, 0 ≤ s i j) ∧ (∀ i j, q i * s i j = q j * s j i) ∧
    (∀ i j, 0 < s i j → 0 < r i j) ∧ (∃ i j, 0 < s i j) ∧
    topValue s δ z ≤ multiscale q s)

def verifyBoxes (q : ι → ℚ) (r : ι → ι → ℚ) (δ t : ℚ)
    (S : Finset (ι → ι → ℚ)) :=
  decide (∀ z ∈ activeBoxes r δ t, ∃ s ∈ S, separates q r δ z s = true)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : OrthonormalBasis ι ℂ H)
variable {q : ι → ℚ} {r s : ι → ι → ℚ} {δ t : ℚ}
variable (hq : ∀ i, 0 < q i) (hn : ∑ i, q i = 1)
local notation "Q" => (fun i => (q i : ℝ))
include hq hn

lemma separator_sound {z : Cell ι} (h : separates q r δ z s = true) :
    ¬ OccupiedOn e q r δ z := by
  rw [separates,decide_eq_true_eq] at h
  obtain ⟨hs,hb,hsup,⟨i,j,hij⟩,hl⟩ := h
  rintro ⟨x,hx⟩
  have hp (k) : 0 < (q k : ℝ) := by exact_mod_cast hq k
  have hu (a b) : 0 ≤ realRates s a b := by unfold realRates; exact_mod_cast hs a b
  have hle : (topValue s δ z : ℝ) ≤ score (realRates s) x :=
    ((Rat.cast_le.mpr hl).trans (multiscale_sound e hq hb hn hs)).trans (score_bound hp hu x)
  apply hle.not_gt
  rw [score_sum,topValue,Rat.cast_sum]
  refine sum_lt_sum (fun k _ => ?_) ⟨(i,j),mem_univ _,?_⟩
  · rw [Rat.cast_mul,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast]
    rcases (hs k.1 k.2).eq_or_lt with he | he
    · simp [realRates,← he]
    exact mul_le_mul_of_nonneg_left (hx k (hsup _ _ he)).le (hu _ _)
  rw [Rat.cast_mul,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast]
  exact mul_lt_mul_of_pos_left (hx (i,j) (hsup i j hij))
    (show 0 < (s i j : ℝ) by exact_mod_cast hij)

lemma verified_lower (hr : ∀ i j, 0 ≤ r i j) (hd : 0 < δ)
    {S : Finset (ι → ι → ℚ)} (hv : verifyBoxes q r δ t S = true) :
    (t : ℝ) ≤ optimum e Q (realRates r) := by
  rw [verifyBoxes,decide_eq_true_eq] at hv
  apply lower_of_exclusion e hq hn hr hd
  intro z hz
  obtain ⟨s,_,hs⟩ := hv z hz
  exact separator_sound e hq hn hs

lemma verified_stop (hr : ∀ i j, 0 ≤ r i j)
    (hb : ∀ i j, q i * r i j = q j * r j i) (hd : 0 < δ)
    {S : Finset (ι → ι → ℚ)} (hv : verifyBoxes q r δ t S = true)
    {n : ℕ} {ε : ℚ} (hw : ceilingAt q r n - t < ε) :
    (t : ℝ) ≤ optimum e Q (realRates r) ∧
      optimum e Q (realRates r) < (t : ℝ) + ε := by
  refine ⟨verified_lower e hq hn hr hd hv,(ceiling_sound e hq hb hn hr n).trans_lt ?_⟩
  exact_mod_cast (show ceilingAt q r n < t + ε by linarith)

end QuantumRelaxation.Grid
