/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.ExactEntropyTest

/-!
# Uniform finite decisions away from the quantum MLSI boundary

## i. Overview

For fixed stationary weights a single sufficiently high grid level works
simultaneously for all rational reversible jump matrices and all candidate
rates outside a one-sided uncertainty interval. The interval scales with
the total jump intensity. The level threshold is existential.

## ii. Key results

- `uniform_window` bounds the error of every passing adaptive query.
- `promise_decision` gives exact agreement under a separation promise.

## iii. Table of contents

- A. Uniform error
- B. Finite decisions

## iv. References

Uses the rate-independent cover from EntropyTests.
-/

@[expose] public section
noncomputable section
open Finset Filter
namespace QuantumRelaxation.Grid

variable {ι H : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : OrthonormalBasis ι ℂ H) (q : ι → ℚ)

/-! ## A. Uniform error -/

/-- The exact rational matrix viewed as real jump intensities. -/
def realRates (r : ι → ι → ℚ) (i j : ι) : ℝ := r i j

lemma uniform_window (hq : ∀ i, 0 < q i) (hn : ∑ i, q i = 1)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ (r : ι → ι → ℚ), (∀ i j, 0 ≤ r i j) →
      (∀ i j, q i * r i j = q j * r j i) → ∀ t : ℚ, level q r t n = true →
      (t : ℝ) ≤ optimum e (fun i => q i) (realRates r) + δ * budget (realRates r) := by
  have hp (i) : 0 < (q i : ℝ) := by exact_mod_cast hq i
  have h1 : ∑ i, (q i : ℝ) = 1 := by exact_mod_cast hn
  have he := trial_exists e hp h1
  filter_upwards [uniform_tests e hp hd] with n hcover
  intro r hr hb t ht
  have hr' (i j) : 0 ≤ realRates r i j := by unfold realRates; exact_mod_cast hr i j
  rw [level,decide_eq_true_eq] at ht
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun x => ?_
  obtain ⟨c,hc,y,hy,hl⟩ := hcover x
  have hh := (passes_iff e q r t c hq hb).mp (ht c hc)
  rw [← hy] at hh
  have hm : (t : ℝ) ≤ score (realRates r) y := (le_div_iff₀ y.property.2).mpr hh
  exact sub_le_iff_le_add.mpr (hm.trans (hl _ hr'))

/-! ## B. Finite decisions -/

lemma promise_decision (hq : ∀ i, 0 < q i) (hn : ∑ i, q i = 1)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (r : ι → ι → ℚ), (∀ i j, 0 ≤ r i j) →
      (∀ i j, q i * r i j = q j * r j i) → ∀ t : ℚ,
      let a := optimum e (fun i => q i) (realRates r)
      (t ≤ a ∨ a + δ * budget (realRates r) < t) →
      (level q r t n = true ↔ (t : ℝ) ≤ a) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (uniform_window e q hq hn hd)
  refine ⟨N,?_⟩
  intro n hnr r hr hb t a h
  constructor
  · intro ht
    exact h.resolve_right (not_lt.mpr (hN n hnr r hr hb t ht))
  intro ht
  by_contra hf
  rw [Bool.not_eq_true] at hf
  exact (not_lt.mpr ht) ((refutation_iff e q r hq hn hr hb t).mp ⟨n,hf⟩)

end QuantumRelaxation.Grid
