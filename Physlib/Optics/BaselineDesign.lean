/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.Optics.CalibrationStability
import Mathlib.Tactic.Linarith

/-!

# Minimax selection of an additional interferometric baseline

Weighted path lengths determine exactly which candidate baselines minimize calibration error.

## i. Overview

A design has separate phase and log amplitude discrepancy budgets. A candidate adds
one baseline with a budget in each channel. The objective is the maximum weighted
error over stations and channels. Weights may depend on the station. Infinite radii
are retained, so even candidates leaving an unobservable mode can be compared.

The score uses shortest paths from the phase reference and shortest odd returns
from each amplitude target. Both can be evaluated on a graph with two copies of each
station, switching copies at each step. A missing route has infinite cost.

## ii. Key results

- `Optics.Interferometry.Design.score_eq` eliminates the optimization over error fields.
- `Optics.Interferometry.Design.optimal_iff` characterizes all minimizing baselines.
- `Optics.Interferometry.Design.select` gives a minimizer for any nonempty finite menu.

## iii. Table of contents

- A. Exact path radii
- B. Candidate design
- C. Baseline selection

## iv. References

- See the sharp walk bounds in `Physlib.Optics.CalibrationStability`.

-/

@[expose] public section

noncomputable section

namespace Optics.Interferometry.Design

open Stability
open scoped ENNReal

/-!

## A. Exact path radii

-/

variable {V : Type*}

/-- Supremum of attainable magnitudes, including unbounded uncertainty. -/
def radius (P : ℝ → Prop) : ℝ≥0∞ := ⨆ t, ⨆ (_ : P t), ENNReal.ofReal t

private lemma radius_eq {P : ℝ → Prop} {a : ℝ≥0∞}
    (h : ∀ t, 0 ≤ t → (P t ↔ ENNReal.ofReal t ≤ a)) : radius P = a := by
  apply le_antisymm
  · refine iSup_le fun t => iSup_le fun ht => ?_
    rcases le_total 0 t with hn | hn
    · exact (h t hn).mp ht
    · rw [ENNReal.ofReal_of_nonpos hn]
      exact bot_le
  · by_contra! hn
    obtain ⟨t, ht, hl, hu⟩ := ENNReal.lt_iff_exists_real_btwn.mp hn
    exact hl.not_ge (le_iSup_of_le t (le_iSup_of_le ((h t ht).mpr hu.le) le_rfl))

/-- Least walk budget with prescribed parity. -/
def distance (E : V → V → ℝ → Prop) (r i : V) (p : Bool) : ℝ≥0∞ :=
  ⨅ s, ⨅ (_ : Walk E r i p s), ENNReal.ofReal s

/-- Either parity can carry phase information, up to the half-turn cap. -/
def phaseCost (E : V → V → ℝ → Prop) (r i : V) : ℝ≥0∞ :=
  min (ENNReal.ofReal Real.pi) (⨅ b, distance E r i b)

/-- Half the cost of the least odd return, with infinity for an empty set. -/
def logCost (E : V → V → ℝ → Prop) (i : V) : ℝ≥0∞ :=
  ⨅ s, ⨅ (_ : Walk E i i true s), ENNReal.ofReal (s / 2)

lemma phase_radius (E : V → V → ℝ → Prop) (r i : V) :
    radius (fun t => ∃ x, PhaseOK E r x ∧ ‖x i‖ = t) = phaseCost E r i := by
  apply radius_eq
  intro t ht
  rw [phase_iff ht, phaseCost, le_min_iff, ENNReal.ofReal_le_ofReal_iff Real.pi_pos.le]
  refine and_congr_right fun _ => ?_
  simp only [distance, le_iInf_iff]
  exact forall_congr' fun b => forall_congr' fun s => forall_congr' fun hw =>
    (ENNReal.ofReal_le_ofReal_iff (Walk.nonneg hw)).symm

lemma log_radius (E : V → V → ℝ → Prop) (i : V) :
    radius (fun t => ∃ x, AmplitudeOK E x ∧ |x i| = t) = logCost E i := by
  apply radius_eq
  intro t ht
  rw [amplitude_iff ht]
  simp only [logCost, le_iInf_iff]
  refine forall_congr' fun s => forall_congr' fun hw => ?_
  rw [ENNReal.ofReal_le_ofReal_iff (div_nonneg (Walk.nonneg hw) (by norm_num : (0 : ℝ) ≤ 2))]
  constructor <;> intro h <;> linarith

/-!

## B. Candidate design

-/

/-- Existing observations with separate budgets and station priorities. -/
structure ArrayPlan (V : Type*) where
  /-- Phase reference. -/
  ref : V
  /-- Available phase observations and their discrepancy bounds. -/
  phase : V → V → ℝ → Prop
  /-- Available log amplitude observations and their discrepancy bounds. -/
  amp : V → V → ℝ → Prop
  /-- Priority per radian. Zero excludes this target. -/
  phaseWeight : V → ℝ≥0∞
  /-- Priority per unit of log amplitude. Zero excludes this target. -/
  logWeight : V → ℝ≥0∞

/-- A proposed measurement between distinct stations. -/
structure Candidate (V : Type*) where
  /-- First station. -/
  left : V
  /-- Second station. -/
  right : V
  /-- Exclude autocorrelations. -/
  distinct : left ≠ right
  /-- Phase discrepancy budget in radians. -/
  phase : ℝ
  /-- Log amplitude discrepancy budget. -/
  amp : ℝ
  /-- Both tolerances are nonnegative. -/
  valid : 0 ≤ phase ∧ 0 ≤ amp

/-- Preserve existing measurements, including parallel ones. -/
def insertEdge (E : V → V → ℝ → Prop) (a b : V) (w : ℝ) (i j : V) (s : ℝ) : Prop :=
  E i j s ∨ (i = a ∧ j = b ∧ s = w)

/-- Add a single observation to both channels. -/
def add (P : ArrayPlan V) (e : Candidate V) : ArrayPlan V :=
  { P with phase := insertEdge P.phase e.left e.right e.phase
           amp := insertEdge P.amp e.left e.right e.amp }

/-- Worst weighted discrepancy allowed by the station error equations. -/
def worst (P : ArrayPlan V) : ℝ≥0∞ :=
  ⨆ i, max (P.phaseWeight i * radius (fun t => ∃ x, PhaseOK P.phase P.ref x ∧ ‖x i‖ = t))
    (P.logWeight i * radius (fun t => ∃ x, AmplitudeOK P.amp x ∧ |x i| = t))

/-- Score using only graph costs. -/
def score (P : ArrayPlan V) : ℝ≥0∞ :=
  ⨆ i, max (P.phaseWeight i * phaseCost P.phase P.ref i) (P.logWeight i * logCost P.amp i)

/-- The two graph calculations recover the exact worst-case loss. -/
lemma score_eq (P : ArrayPlan V) : score P = worst P := by
  simp only [worst, phase_radius, log_radius, score]

private lemma keep {E : V → V → ℝ → Prop} {r i : V} {p : Bool} {s : ℝ}
    (h : Walk E r i p s) (a b : V) (w : ℝ) : Walk (insertEdge E a b w) r i p s := by
  induction h with
  | start => exact .start
  | step _ he ih =>
    apply ih.step
    exact ⟨he.1, he.2.imp Or.inl Or.inl⟩

/-- An additional baseline can never increase the worst-case uncertainty. -/
lemma add_le (P : ArrayPlan V) (e : Candidate V) : worst (add P e) ≤ worst P := by
  rw [← score_eq, ← score_eq]
  apply iSup_mono
  intro i
  apply max_le_max
  · apply mul_le_mul_of_nonneg_left _ bot_le
    apply min_le_min le_rfl
    exact iInf_mono fun b => iInf_mono fun s => le_iInf fun h =>
      iInf_le _ (keep h e.left e.right e.phase)
  · apply mul_le_mul_of_nonneg_left _ bot_le
    exact iInf_mono fun s => le_iInf fun h => iInf_le _ (keep h e.left e.right e.amp)

/-!

## C. Baseline selection

-/

/-- A minimizing candidate, allowing ties. -/
def Optimal (P : ArrayPlan V) (menu : Finset (Candidate V)) (e : Candidate V) : Prop :=
  e ∈ menu ∧ ∀ f ∈ menu, worst (add P e) ≤ worst (add P f)

/-- Exact selection by shortest-path scores, including disconnected candidates. -/
lemma optimal_iff (P : ArrayPlan V) (menu : Finset (Candidate V)) (e : Candidate V) :
    Optimal P menu e ↔ e ∈ menu ∧ ∀ f ∈ menu, score (add P e) ≤ score (add P f) := by
  simp only [Optimal, score_eq]

/-- Every nonempty finite menu has an optimal baseline. -/
lemma select (P : ArrayPlan V) (menu : Finset (Candidate V)) (hm : menu.Nonempty) :
    ∃ e, Optimal P menu e := by
  obtain ⟨e, he, h⟩ := menu.exists_min_image (fun f => score (add P f)) hm
  exact ⟨e, (optimal_iff P menu e).mpr ⟨he, h⟩⟩

/-- Strict phase targets reduce to finding a short path unless the cap already suffices. -/
lemma phase_below (E : V → V → ℝ → Prop) (r i : V) (b : ℝ≥0∞) :
    phaseCost E r i < b ↔ ENNReal.ofReal Real.pi < b ∨
      ∃ p s, Walk E r i p s ∧ ENNReal.ofReal s < b := by
  simp only [phaseCost, min_lt_iff, distance, iInf_lt_iff, exists_prop]

/-- A strict log gain target is met exactly when a short enough odd return exists. -/
lemma log_below (E : V → V → ℝ → Prop) (i : V) (b : ℝ≥0∞) :
    logCost E i < b ↔ ∃ s, Walk E i i true s ∧ ENNReal.ofReal (s / 2) < b := by
  simp only [logCost, iInf_lt_iff, exists_prop]

/-- A certificate for an optimal choice. Supply path bounds for the proposed baseline
and a feasible adversarial phase or amplitude perturbation for each competing design. -/
lemma certify (P : ArrayPlan V) (menu : Finset (Candidate V)) (e : Candidate V)
    (he : e ∈ menu) (B : ℝ≥0∞)
    (upper : ∀ i, P.phaseWeight i * phaseCost (add P e).phase P.ref i ≤ B ∧
      P.logWeight i * logCost (add P e).amp i ≤ B)
    (lower : ∀ f ∈ menu, f ≠ e → ∃ i,
      (∃ x, PhaseOK (add P f).phase P.ref x ∧ B ≤ P.phaseWeight i * ENNReal.ofReal ‖x i‖) ∨
      (∃ x, AmplitudeOK (add P f).amp x ∧ B ≤ P.logWeight i * ENNReal.ofReal |x i|)) :
    Optimal P menu e := by
  refine ⟨he, fun f hf => ?_⟩
  by_cases h : f = e
  · subst f; exact le_rfl
  apply le_trans (b := B)
  · rw [← score_eq]
    exact iSup_le fun i => max_le (upper i).1 (upper i).2
  obtain ⟨i, hi⟩ := lower f hf h
  apply le_iSup_of_le i
  rcases hi with ⟨x, hx, hb⟩ | ⟨x, hx, hb⟩
  · apply le_max_of_le_left
    exact hb.trans (mul_le_mul_of_nonneg_left (le_iSup_of_le ‖x i‖
      (le_iSup_of_le ⟨x, hx, rfl⟩ le_rfl)) bot_le)
  · apply le_max_of_le_right
    exact hb.trans (mul_le_mul_of_nonneg_left (le_iSup_of_le |x i|
      (le_iSup_of_le ⟨x, hx, rfl⟩ le_rfl)) bot_le)

end Optics.Interferometry.Design

end
