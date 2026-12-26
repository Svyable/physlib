/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.FluidDynamics.ResistiveFlux
public import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.Linarith

/-!

# Connectivity of resistive flux superlevel sets

A change in the level at which two probes connect forces a minimum energy loss.

## i. Overview

Sample a scalar flux function by linear tests of a finite magnetic state. A test
can already include subtraction of a common reference measurement. The probes
connect at a given level if a connected set above that level contains both.
The domain may be continuous and the family of tests infinite. No maximizing
connecting set is needed. The estimate concerns this scalar flux topology,
without identifying it with three dimensional field line connectivity.

## ii. Key results

- `FluidDynamics.Ohmic.level_shift` bounds the displacement of the connectivity threshold.
- `FluidDynamics.Ohmic.reconnection_cost` bounds dissipation from a change of threshold.

## iii. Table of contents

- A. Connectivity levels
- B. Energy cost

## iv. References

* H. Goedbloed, R. Keppens and S. Poedts, Magnetohydrodynamics of Laboratory and
  Astrophysical Plasmas, for resistive induction. [ref: goedbloed_keppens_poedts_2019]
-/

@[expose] public noncomputable section

namespace FluidDynamics.Ohmic

open Set

variable {X : Type*} [TopologicalSpace X] {x y : X} {f g : X → ℝ}

/-!

## A. Connectivity levels

-/

/-- Levels admitting a connected bridge between the two probes. -/
def levels (f : X → ℝ) (x y : X) : Set ℝ :=
  {c | ∃ s : Set X, IsConnected s ∧ x ∈ s ∧ y ∈ s ∧ ∀ z ∈ s, c ≤ f z}

/-- A uniform perturbation preserves every bridge after lowering its level. -/
lemma bridge {d c : ℝ} (h : ∀ z, f z - g z ≤ d) (hc : c ∈ levels f x y) :
    c - d ∈ levels g x y := by
  obtain ⟨s, hs, hx, hy, he⟩ := hc
  exact ⟨s, hs, hx, hy, fun z hz => by linarith [h z, he z hz]⟩

private lemma bounded (f : X → ℝ) (x y : X) : BddAbove (levels f x y) := by
  refine ⟨f x, ?_⟩
  rintro _ ⟨s, _, hx, _, he⟩
  exact he x hx

private lemma shift {d : ℝ} (h : ∀ z, f z - g z ≤ d) (hf : (levels f x y).Nonempty) :
    sSup (levels f x y) - sSup (levels g x y) ≤ d := by
  apply sub_le_iff_le_add.mpr
  apply csSup_le hf
  intro c hc
  exact sub_le_iff_le_add'.mp (le_csSup (bounded g x y) (bridge h hc))

/-- The highest connectivity level changes by at most the uniform perturbation,
even if the supremum is never attained. -/
lemma level_shift {d : ℝ} (h : ∀ z, |f z - g z| ≤ d) (hf : (levels f x y).Nonempty) :
    |sSup (levels f x y) - sSup (levels g x y)| ≤ d := by
  have hp (z : X) := (abs_le.mp (h z)).2
  obtain ⟨c, hc⟩ := hf
  rw [abs_sub_le_iff]
  exact ⟨shift hp ⟨c, hc⟩, shift (fun z => by linarith [(abs_le.mp (h z)).1])
    ⟨_, bridge hp hc⟩⟩

/-!

## B. Energy cost

-/

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The squared change of connectivity threshold is bounded by the dissipated
energy times the duration and a uniform bound on the heating of each test. -/
lemma reconnection_cost (C : κ → ι → ℝ) (A : X → ι → ℝ)
    {η : ℝ → κ → ℝ} {B : ℝ → ι → ℝ} {a b R : ℝ} (hab : a ≤ b)
    (hη : ∀ t ∈ Ioo a b, ∀ j, 0 ≤ η t j)
    (hr : ∀ z, ∀ t ∈ Ioo a b, heating C (η t) (A z) ≤ R)
    (h : ∀ t ∈ Icc a b, ∀ i, HasDerivAt (fun s => B s i) (rate C (η t) (B t) i) t)
    (ha : (levels (fun z => measuredFlux (A z) (B a)) x y).Nonempty) :
    (sSup (levels (fun z => measuredFlux (A z) (B b)) x y) -
      sSup (levels (fun z => measuredFlux (A z) (B a)) x y)) ^ 2 ≤
      R * (b - a) * (energy (B a) - energy (B b)) := by
  let D := R * (b - a) * (energy (B a) - energy (B b))
  have hs (z : X) : (measuredFlux (A z) (B b) - measuredFlux (A z) (B a)) ^ 2 ≤ D :=
    flux_change_sq_le C (A z) hab hη (hr z) h
  have hn := (sq_nonneg _).trans (hs x)
  have hd (z : X) : |measuredFlux (A z) (B a) - measuredFlux (A z) (B b)| ≤
      Real.sqrt D := by
    rw [abs_sub_comm]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact hs z
  have ht := level_shift (g := fun z => measuredFlux (A z) (B b)) hd ha
  rw [← sq_abs, abs_sub_comm]
  exact (pow_le_pow_left₀ (abs_nonneg _) ht 2).trans_eq (Real.sq_sqrt hn)

end FluidDynamics.Ohmic
