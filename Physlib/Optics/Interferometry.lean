/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Interferometric closure and station calibration

Reference triangles and quadrangles determine visibility data up to station gains.

## i. Overview

One station is designated as the reference. The remaining stations have type `ι`.
We use phase modulo a full turn and log amplitude, so the model describes nonzero
visibilities. The gain at each station is constant over the measurements compared.
The reference phase is fixed to zero since a common phase cancels on every baseline.

The converse uses a complete array. Two distinct nonreference stations suffice to
determine the reference log gain. No autocorrelations are used. Reconstruction here
concerns the gains relating two data sets, without any claim of a unique sky image.

## ii. Key results

- `Optics.Interferometry.Calibrates.sameClosures` proves gain invariance.
- `Optics.Interferometry.sameClosures_iff` proves existence and uniqueness of calibration.

## iii. Table of contents

- A. Visibility data and gains
- B. Closure observables
- C. Reconstruction

## iv. References

- Blackburn et al., Closure Statistics in Interferometric Data, ApJ 894, 31 (2020).
  https://doi.org/10.3847/1538-4357/ab8469

-/

@[expose] public section

noncomputable section

namespace Optics.Interferometry

/-!

## A. Visibility data and gains

-/

/-- Polar coordinates of visibilities. Reference baselines point from station `i`
to the reference. Values on the diagonal of the two baseline tables are ignored. -/
structure Data (ι : Type*) where
  /-- Phase on a reference baseline. -/
  refPhase : ι → Real.Angle
  /-- Log amplitude on a reference baseline. -/
  refLog : ι → ℝ
  /-- Phase on the oriented baseline from `i` to `j`. -/
  phase : ι → ι → Real.Angle
  /-- Log amplitude on a baseline between nonreference stations. -/
  logAmp : ι → ι → ℝ
  /-- Reversal preserves amplitude. -/
  symm : ∀ i j, logAmp i j = logAmp j i
  /-- Reversal negates phase. -/
  reverse : ∀ i j, i ≠ j → phase i j = -phase j i

/-- Station gains in the convention where the reference phase vanishes. -/
@[ext]
structure Gain (ι : Type*) where
  /-- Log gain of the reference. -/
  refLog : ℝ
  /-- Log gains of all other stations. -/
  logAmp : ι → ℝ
  /-- Phase offsets relative to the reference. -/
  phase : ι → Real.Angle

variable {ι : Type*} {X Y : Data ι} {g : Gain ι}

/-- Station phases enter as differences and log gains as sums. -/
def Calibrates (X Y : Data ι) (g : Gain ι) : Prop :=
  (∀ i, Y.refPhase i = X.refPhase i + g.phase i) ∧
  (∀ i, Y.refLog i = X.refLog i + g.logAmp i + g.refLog) ∧
  (∀ i j, i ≠ j → Y.phase i j = X.phase i j + g.phase i - g.phase j) ∧
  (∀ i j, i ≠ j → Y.logAmp i j = X.logAmp i j + g.logAmp i + g.logAmp j)

/-!

## B. Closure observables

-/

/-- Phase around the triangle from `i` to `j` to the reference and back. -/
def triangle (X : Data ι) (i j : ι) : Real.Angle :=
  X.phase i j + X.refPhase j - X.refPhase i

/-- Removing both reference log amplitudes leaves a common reference gain term. -/
def residual (X : Data ι) (i j : ι) : ℝ :=
  X.logAmp i j - X.refLog i - X.refLog j

/-- Log of the amplitude ratio on the quadrangle with vertices `i, j, ref, k`. -/
def quadrangle (X : Data ι) (i j k : ι) : ℝ :=
  residual X i j - residual X i k

/-- Equality of the closures through a single reference station. -/
def SameClosures (X Y : Data ι) : Prop :=
  (∀ i j, i ≠ j → triangle X i j = triangle Y i j) ∧
  (∀ i j k, i ≠ j → i ≠ k → j ≠ k → quadrangle X i j k = quadrangle Y i j k)

/-- The residual shift reads off twice the negative reference log gain. -/
lemma Calibrates.residual_eq (h : Calibrates X Y g) {i j : ι} (hij : i ≠ j) :
    residual Y i j = residual X i j - 2 * g.refLog := by
  unfold residual
  rw [h.2.2.2 i j hij, h.2.1 i, h.2.1 j]
  ring

/-- Both closure observables cancel all station gains. -/
lemma Calibrates.sameClosures (h : Calibrates X Y g) : SameClosures X Y := by
  constructor
  · intro i j hij
    unfold triangle
    rw [h.2.2.1 i j hij, h.1 i, h.1 j]
    abel
  · intro i j k hij hik _
    unfold quadrangle
    rw [h.residual_eq hij, h.residual_eq hik]
    ring

/-!

## C. Reconstruction

-/

private lemma residual_symm (X : Data ι) (i j : ι) : residual X i j = residual X j i := by
  unfold residual
  rw [X.symm i j]
  ring

private lemma row_eq (h : SameClosures X Y) {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) :
    residual X i j - residual Y i j = residual X i k - residual Y i k := by
  by_cases hjk : j = k
  · rw [hjk]
  have he := h.2 i j k hij hik hjk
  unfold quadrangle at he
  linarith

/-- Quadrangles compare adjacent edges. Symmetry extends the comparison to any two edges. -/
lemma SameClosures.shift_eq (h : SameClosures X Y) {a b i j : ι} (hab : a ≠ b) (hij : i ≠ j) :
    residual X i j - residual Y i j = residual X a b - residual Y a b := by
  by_cases hia : i = a
  · subst i
    exact row_eq h hij hab
  rw [row_eq h hij hia, residual_symm X i a, residual_symm Y i a]
  exact row_eq h (Ne.symm hia) hab

/-- Recover the gains using the reference baselines and one additional edge `a b`. -/
def reconstruct (X Y : Data ι) (a b : ι) : Gain ι :=
  let c := (residual X a b - residual Y a b) / 2
  ⟨c, fun i => Y.refLog i - X.refLog i - c, fun i => Y.refPhase i - X.refPhase i⟩

/-- Equal closures make the reconstructed gains work on every baseline. -/
lemma SameClosures.calibrates (h : SameClosures X Y) {a b : ι} (hab : a ≠ b) :
    Calibrates X Y (reconstruct X Y a b) := by
  unfold Calibrates
  simp only [reconstruct]
  refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
  · abel
  · ring
  · have ht := h.1 i j hij
    unfold triangle at ht
    rw [eq_sub_iff_add_eq.mpr (sub_eq_iff_eq_add.mp ht.symm)]
    abel
  · have hs := h.shift_eq hab hij
    unfold residual at *
    linarith

/-- Every compatible gain agrees with the explicit reconstruction. -/
lemma Calibrates.eq_reconstruct (h : Calibrates X Y g) {a b : ι} (hab : a ≠ b) :
    g = reconstruct X Y a b := by
  have hc := h.residual_eq hab
  ext i <;> simp only [reconstruct]
  · linarith
  · linarith [h.2.1 i]
  · rw [h.1 i]
    abel

/-- Reference closures are complete invariants once the common phase is fixed. -/
lemma sameClosures_iff {a b : ι} (hab : a ≠ b) :
    SameClosures X Y ↔ ∃! g, Calibrates X Y g := by
  constructor
  · intro h
    exact ⟨_, h.calibrates hab, fun _ hg => hg.eq_reconstruct hab⟩
  · rintro ⟨g, hg, _⟩
    exact hg.sameClosures

end Optics.Interferometry

end
