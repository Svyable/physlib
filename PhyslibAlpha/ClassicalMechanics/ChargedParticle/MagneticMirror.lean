/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.IntermediateValue

/-!

# Magnetic mirrors

The first zero of parallel kinetic energy along a prescribed field line.

## i. Overview

In the static guiding centre model the total energy `E` and magnetic moment `μ` are fixed.
For field strength `B` and electric potential `φ` along the line, the effective potential
is `μ B + q φ`. The parallel kinetic energy available at a position is the difference
between `E` and this potential. A negative difference excludes that position.

The model assumes adiabatic invariance. A zero need not imply reversal or arrival in
finite time. In particular the profile may touch the energy level at a stationary point.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.firstMirrorPoint_iff` characterizes the first zero
  by the existence of a barrier anywhere along a continuous profile.
- `ClassicalMechanics.ChargedParticle.mirror_iff_perpEnergy` gives the loss cone boundary
  for constant electric potential.

## iii. Table of contents

- A. The effective potential
- B. The loss cone

## iv. References

* R. Fitzpatrick,
  [Magnetic Mirrors](https://farside.ph.utexas.edu/teaching/plasma/Plasmahtml/node23.html).
  [ref: fitzpatrick_magnetic_mirrors]
-/

@[expose] public noncomputable section

open Set

namespace ClassicalMechanics.ChargedParticle

variable (S : ChargedParticle)

/-!

## A. The effective potential

-/

/-- Effective potential along a field line in a static field with fixed magnetic moment. -/
def mirrorPotential (μ : ℝ) (B φ : ℝ → ℝ) (s : ℝ) : ℝ :=
  μ * B s + S.charge * φ s

/-- Starting with positive parallel kinetic energy, there is a first zero precisely when
the effective potential reaches or exceeds the total energy somewhere on the segment. -/
lemma firstMirrorPoint_iff {μ E a b : ℝ} {B φ : ℝ → ℝ}
    (hB : ContinuousOn B (Icc a b)) (hφ : ContinuousOn φ (Icc a b))
    (ha : S.mirrorPotential μ B φ a < E) :
    (∃ x ∈ Ioc a b, S.mirrorPotential μ B φ x = E ∧
      ∀ y ∈ Ico a x, S.mirrorPotential μ B φ y < E) ↔
    ∃ z ∈ Icc a b, E ≤ S.mirrorPotential μ B φ z := by
  let U := S.mirrorPotential μ B φ
  have hc : ContinuousOn U (Icc a b) := (hB.const_mul μ).add (hφ.const_mul S.charge)
  have hit (z : ℝ) (hz : z ∈ Icc a b) (he : E ≤ U z) : ∃ x ∈ Icc a z, U x = E :=
    intermediate_value_Icc hz.1 (hc.mono (Icc_subset_Icc_right hz.2)) ⟨ha.le, he⟩
  constructor
  · rintro ⟨x, hx, he, -⟩
    exact ⟨x, ⟨hx.1.le, hx.2⟩, he.ge⟩
  rintro ⟨z, hz, he⟩
  obtain ⟨w, hw, hwe⟩ := hit z hz he
  have hk : IsCompact (Icc a b ∩ U ⁻¹' {E}) :=
    isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨x, ⟨hx, hxe⟩, hmin⟩ := hk.exists_isLeast
    ⟨w, ⟨hw.1, hw.2.trans hz.2⟩, hwe⟩
  have hxE : U x = E := hxe
  have hax : a < x := hx.1.lt_of_ne fun h => ha.ne (h ▸ hxE : U a = E)
  refine ⟨x, ⟨hax, hx.2⟩, hxe, ?_⟩
  intro y hy
  by_contra! h
  obtain ⟨t, ht, htEq⟩ := hit y ⟨hy.1, hy.2.le.trans hx.2⟩ h
  exact (ht.2.trans_lt hy.2).not_ge (hmin ⟨⟨ht.1, ht.2.trans (hy.2.le.trans hx.2)⟩, htEq⟩)

/-!

## B. The loss cone

-/

/-- With constant electric potential, the first zero occurs exactly when the peak
field times the initial perpendicular energy reaches the initial field times the
total kinetic energy. The product form includes equality without division. -/
lemma mirror_iff_perpEnergy {μ K T a b p : ℝ} {B : ℝ → ℝ} (V : ℝ)
    (hB : ContinuousOn B (Icc a b)) (ha : 0 < B a) (hμ : 0 ≤ μ)
    (hK : K = μ * B a) (hT : K < T) (hp : p ∈ Icc a b) (hmax : IsMaxOn B (Icc a b) p) :
    (∃ x ∈ Ioc a b, S.mirrorPotential μ B (fun _ => V) x = T + S.charge * V ∧
      ∀ y ∈ Ico a x, S.mirrorPotential μ B (fun _ => V) y < T + S.charge * V) ↔
    T * B a ≤ K * B p := by
  have hstart : S.mirrorPotential μ B (fun _ => V) a < T + S.charge * V :=
    add_lt_add_left (hK ▸ hT : μ * B a < T) _
  rw [S.firstMirrorPoint_iff hB continuousOn_const hstart, hK, mul_right_comm μ (B a) (B p),
    mul_le_mul_iff_left₀ ha]
  constructor
  · rintro ⟨z, hz, he⟩
    exact (le_of_add_le_add_right he).trans (mul_le_mul_of_nonneg_left (hmax hz) hμ)
  · exact fun h => ⟨p, hp, add_le_add_left h _⟩

end ClassicalMechanics.ChargedParticle
