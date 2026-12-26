/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.Optics.FringeContrast
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Binary source resolution under bounded noise

A strict chord threshold detects an equal-total-flux binary against a single source.

## i. Overview

Measurements are squared visibility amplitudes with absolute errors per baseline.
Both hypotheses receive the same error allowance. A common observation may be
chosen independently on each baseline. Equality at the threshold remains ambiguous.

A designer supplies a menu, a calibration risk and the binaries that must be resolved.
Minimizing risk subject to the chord tests gives the exact constrained optimum.

## ii. Key results

- `Optics.BinaryResolution.detect_iff` eliminates the unknown noisy readings.
- `Optics.BinaryResolution.optimal_iff` replaces all resolution constraints by chord tests.
- `Optics.BinaryResolution.select` gives an optimal feasible design.
- `Optics.BinaryResolution.frontier` identifies the sharp noise limit at fixed risk.

## iii. Table of contents

- A. Noisy squared visibility
- B. Constrained array design
- C. Resolution at fixed calibration budget

## iv. References

- See the finite visibility model in `Physlib.Optics.FringeContrast`.

-/

@[expose] public section

noncomputable section

namespace Optics.BinaryResolution

open FringeContrast
open scoped ENNReal

/-!

## A. Noisy squared visibility

-/

/-- Squared visibility amplitude of a pair with fluxes `a` and `b`. -/
def power (a b s t : ℝ) : ℝ :=
  ‖visibility (fun i : Bool => if i then a else b) (fun i => if i then s else t)‖ ^ 2

/-- Loss relative to an unresolved source of identical total flux. -/
lemma loss (a b s t : ℝ) :
    (a + b) ^ 2 - power a b s t = a * b * ‖phasor s - phasor t‖ ^ 2 := by
  have h := deficit_eq (fun i : Bool => if i then a else b) (fun i => if i then s else t)
  unfold power
  simp only [deficit, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, sub_self,
    norm_zero, norm_sub_rev (phasor t) (phasor s)] at h ⊢
  linarith

variable {K : Type*}

/-- Both hypotheses allow exactly the same recorded vector. -/
def Ambiguous (a b : ℝ) (s t ε : K → ℝ) : Prop :=
  ∃ y : K → ℝ, ∀ k, |y k - (a + b) ^ 2| ≤ ε k ∧ |y k - power a b (s k) (t k)| ≤ ε k

/-- A binary is distinguishable exactly when one baseline exceeds twice its noise budget. -/
lemma detect_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (s t ε : K → ℝ) :
    ¬ Ambiguous a b s t ε ↔ ∃ k, 2 * ε k < a * b * ‖phasor (s k) - phasor (t k)‖ ^ 2 := by
  constructor
  · intro hn
    by_contra! h
    apply hn
    refine ⟨fun k => ((a + b) ^ 2 + power a b (s k) (t k)) / 2, fun k => ?_⟩
    have hl := loss a b (s k) (t k)
    have hp := mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖phasor (s k) - phasor (t k)‖)
    rw [abs_le, abs_le]
    constructor <;> constructor <;> linarith [h k]
  · rintro ⟨k, hk⟩ ⟨y, hy⟩
    have h₁ := (abs_le.mp (hy k).1).1
    have h₂ := (abs_le.mp (hy k).2).2
    linarith [loss a b (s k) (t k)]

/-!

## B. Constrained array design

-/

variable {D P : Type*}

/-- The binary alternatives indexed by `P` and the instrument response of each design. -/
structure Survey (D P K : Type*) where
  /-- First source flux. -/
  a : P → ℝ
  /-- Second source flux. -/
  b : P → ℝ
  /-- Physical flux constraints. -/
  flux : ∀ p, 0 ≤ a p ∧ 0 ≤ b p
  /-- First component phases. -/
  s : D → P → K → ℝ
  /-- Second component phases. -/
  t : D → P → K → ℝ
  /-- Absolute squared-amplitude errors. -/
  noise : D → K → ℝ
  /-- Nonnegative measurement tolerances. -/
  valid : ∀ d k, 0 ≤ noise d k
  /-- Worst calibration loss, possibly infinite. -/
  risk : D → ℝ≥0∞

variable (A : Survey D P K)

/-- Every target is distinguishable. -/
def Resolves (d : D) : Prop :=
  ∀ p, ¬ Ambiguous (A.a p) (A.b p) (A.s d p) (A.t d p) (A.noise d)

/-- The exact baseline test for each target. -/
def Passes (d : D) : Prop :=
  ∀ p, ∃ k, 2 * A.noise d k <
    A.a p * A.b p * ‖phasor (A.s d p k) - phasor (A.t d p k)‖ ^ 2

lemma resolves_iff (d : D) : Resolves A d ↔ Passes A d :=
  forall_congr' fun p => detect_iff (A.flux p).1 (A.flux p).2 _ _ _

/-- A design that resolves all targets with least calibration risk. -/
def Optimal (menu : Finset D) (d : D) : Prop :=
  d ∈ menu ∧ Resolves A d ∧ ∀ f ∈ menu, Resolves A f → A.risk d ≤ A.risk f

/-- Chord tests characterize every optimum, including ties. -/
lemma optimal_iff (menu : Finset D) (d : D) :
    Optimal A menu d ↔ d ∈ menu ∧ Passes A d ∧
      ∀ f ∈ menu, Passes A f → A.risk d ≤ A.risk f := by
  simp only [Optimal, resolves_iff]

/-- Existence needs only one feasible candidate in a finite menu. -/
lemma select (menu : Finset D) (h : ∃ d ∈ menu, Passes A d) : ∃ d, Optimal A menu d := by
  classical
  obtain ⟨e, he, hp⟩ := h
  obtain ⟨d, hd, hm⟩ := (menu.filter (Passes A)).exists_min_image A.risk
    ⟨e, Finset.mem_filter.mpr ⟨he, hp⟩⟩
  obtain ⟨hd, ht⟩ := Finset.mem_filter.mp hd
  exact ⟨d, (optimal_iff A menu d).mpr ⟨hd, ht, fun f hf hq =>
    hm f (Finset.mem_filter.mpr ⟨hf, hq⟩)⟩⟩

/-!

## C. Resolution at fixed calibration budget

-/

variable [Fintype P] [Nonempty P] [Fintype K] [Nonempty K]

/-- The weakest target's best baseline determines the signed extra noise margin. -/
def margin (d : D) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun p =>
    Finset.univ.sup' Finset.univ_nonempty fun k =>
      A.a p * A.b p * ‖phasor (A.s d p k) - phasor (A.t d p k)‖ ^ 2 / 2 - A.noise d k

/-- All targets remain distinguishable after adding the same tolerance on every baseline. -/
def Robust (d : D) (δ : ℝ) : Prop :=
  ∀ p, ¬ Ambiguous (A.a p) (A.b p) (A.s d p) (A.t d p) (fun k => A.noise d k + δ)

/-- The boundary itself admits an ambiguous observation for at least one target. -/
lemma robust_iff (d : D) (δ : ℝ) : Robust A d δ ↔ δ < margin A d := by
  simp only [Robust, margin, Finset.lt_inf'_iff, Finset.lt_sup'_iff, Finset.mem_univ,
    true_implies, true_and]
  refine forall_congr' fun p => ?_
  rw [detect_iff (A.flux p).1 (A.flux p).2]
  exact exists_congr fun k => by constructor <;> intro h <;> linarith

/-- One budget-feasible design works for every attainable extra noise level.
A nonpositive optimal margin rules out resolution even at the original noise level. -/
lemma frontier (menu : Finset D) (B : ℝ≥0∞) (h : ∃ d ∈ menu, A.risk d ≤ B) :
    ∃ d ∈ menu, A.risk d ≤ B ∧ ∀ δ : ℝ,
      ((∃ f ∈ menu, A.risk f ≤ B ∧ Robust A f δ) ↔ δ < margin A d) := by
  classical
  obtain ⟨e, he, hb⟩ := h
  obtain ⟨d, hd, hm⟩ := (menu.filter (fun f => A.risk f ≤ B)).exists_max_image
    (margin A) ⟨e, Finset.mem_filter.mpr ⟨he, hb⟩⟩
  obtain ⟨hd, hd'⟩ := Finset.mem_filter.mp hd
  refine ⟨d, hd, hd', fun δ => ⟨?_, fun hl => ⟨d, hd, hd', (robust_iff A d δ).mpr hl⟩⟩⟩
  rintro ⟨f, hf, hf', hr⟩
  exact lt_of_lt_of_le ((robust_iff A f δ).mp hr) (hm f (Finset.mem_filter.mpr ⟨hf, hf'⟩))

end Optics.BinaryResolution

end
