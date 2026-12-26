/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.Optics.FringeContrast
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!

# Translation aliases in a planar interferometer

Only baselines with nonzero complex visibility constrain a translation of the sky.

## i. Overview

Positions are planar angular coordinates and projected baselines are in wavelengths.
Equality means equality of calibrated complex measurements, including their phases.
Two independent active baselines define a reciprocal lattice. Further active baselines
can remove lattice points. Without independence the alias set need not be discrete.

## ii. Key results

- `Optics.SpatialAliasing.invisible_iff` identifies the active integer constraints.
- `Optics.SpatialAliasing.lattice_iff` gives explicit reciprocal lattice coordinates.

## iii. Table of contents

- A. Active baselines
- B. Reciprocal lattice

## iv. References

- Thompson, Moran and Swenson, Interferometry and Synthesis in Radio Astronomy (2017).
  https://doi.org/10.1007/978-3-319-44431-4

-/

@[expose] public section

noncomputable section

namespace Optics.SpatialAliasing

open FringeContrast

/-!

## A. Active baselines

-/

/-- A planar position or projected baseline. -/
abbrev Point := ℝ × ℝ

/-- Phase advance in cycles. -/
def cycles (u x : Point) : ℝ := u.1 * x.1 + u.2 * x.2

/-- Fourier response at a single source position. -/
def phase (u x : Point) : ℝ := -2 * Real.pi * cycles u x

variable {P K : Type*} [Fintype P]

/-- Complex Fourier sample on the indicated baseline. -/
def sample (w : P → ℝ) (x : P → Point) (u : Point) : ℂ :=
  visibility w fun i => phase u (x i)

/-- Translation multiplies each visibility by a single phase factor. -/
lemma translate (w : P → ℝ) (x : P → Point) (u d : Point) :
    sample w (fun i => x i + d) u = sample w x u * phasor (phase u d) := by
  have he (y : Point) : phase u (y + d) = phase u y + phase u d := by
    simp only [phase, cycles, Prod.fst_add, Prod.snd_add]
    ring
  simp only [sample, visibility, Finset.sum_mul, he, phasor, Complex.ofReal_add,
    add_mul, Complex.exp_add, mul_assoc]

/-- A unit phase factor occurs exactly at integral cycles. -/
lemma one_iff (u d : Point) :
    phasor (phase u d) = 1 ↔ ∃ n : ℤ, cycles u d = n := by
  rw [← show phasor 0 = 1 by simp [phasor], phasor_eq_iff, sub_zero]
  unfold phase
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    push_cast
    apply mul_left_cancel₀ Real.pi_pos.ne'
    linarith
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    rw [hn]
    push_cast
    ring

/-- A shift is invisible precisely on the intersection of the active phase constraints. -/
lemma invisible_iff (w : P → ℝ) (x : P → Point) (u : K → Point) (d : Point) :
    (∀ k, sample w (fun i => x i + d) (u k) = sample w x (u k)) ↔
    ∀ k, sample w x (u k) ≠ 0 → ∃ n : ℤ, cycles (u k) d = n := by
  refine forall_congr' fun k => ?_
  rw [translate, ← one_iff]
  by_cases h : sample w x (u k) = 0
  · simp [h]
  · simp [h]

/-!

## B. Reciprocal lattice

-/

/-- Oriented area of two projected baselines. -/
def area (u v : Point) : ℝ := u.1 * v.2 - u.2 * v.1

/-- Shift corresponding to an integer number of turns on each independent baseline. -/
def reciprocal (u v : Point) (m n : ℤ) : Point :=
  (((m : ℝ) * v.2 - u.2 * n) / area u v, (u.1 * n - (m : ℝ) * v.1) / area u v)

/-- Exact lattice, with no restriction to a single field of view. -/
lemma lattice_iff (u v d : Point) (h : area u v ≠ 0) :
    ((∃ m : ℤ, cycles u d = m) ∧ (∃ n : ℤ, cycles v d = n)) ↔
      ∃ m n : ℤ, d = reciprocal u v m n := by
  constructor
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    refine ⟨m, n, ?_⟩
    unfold reciprocal
    rw [← hm, ← hn]
    apply Prod.ext <;> apply (eq_div_iff h).mpr <;> unfold area cycles <;> ring
  · rintro ⟨m, n, rfl⟩
    refine ⟨⟨m, ?_⟩, ⟨n, ?_⟩⟩ <;> simp only [cycles, reciprocal] <;>
      field_simp <;> unfold area <;> ring

end Optics.SpatialAliasing

end
