/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.CubicTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Ordered charge transport
Control interval charge by particle displacements and local reference mass.

## i. Overview

A label is cumulative charge, with the lower endpoint excluded. Labels can
share a position. Quantile comparison gives a spatial estimate even for atoms.
For continuous field differences, equal voltage fixes the additive constant.
The cubic inverse then controls zeros near a cold turning point.

## ii. Key results

* `shift_iff` characterizes one-sided particle displacement by cumulative charge.
* `interval_bound` uses only two local reference masses.
* `Ranked.turn` bounds every competing zero.

## iii. Table of contents

- A. Rank comparison
- B. Interval charge
- C. Common voltage

## iv. References

The inverse estimate is from CubicTransport.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Charge

/-! ## A. Rank comparison -/

/-- Cumulative charge F and positions X indexed by charge in (0,M]. -/
structure Ranked (M : ℝ) (F X : ℝ → ℝ) : Prop where
  bounds : ∀ x, 0 ≤ F x ∧ F x ≤ M
  cut : ∀ a, 0 < a → a ≤ M → ∀ x, X a ≤ x ↔ a ≤ F x

variable {M r b : ℝ} {F G X Y : ℝ → ℝ}

/-- The shift can have either sign. No strict separation of particles is required. -/
lemma Ranked.shift_iff (f : Ranked M F X) (g : Ranked M G Y) :
    (∀ a, 0 < a → a ≤ M → X a ≤ Y a + r) ↔ ∀ x, G x ≤ F (x + r) := by
  constructor
  · intro h x
    rcases le_or_gt (G x) 0 with h0 | h0
    · exact h0.trans (f.bounds _).1
    have hm := (g.bounds x).2
    exact (f.cut _ h0 hm _).mp ((h _ h0 hm).trans
      (add_le_add_left ((g.cut _ h0 hm x).mpr le_rfl) r))
  · intro h a ha hm
    exact (f.cut _ ha hm _).mpr (((g.cut _ ha hm _).mp le_rfl).trans (h _))

/-! ## B. Interval charge -/

/-- Only charge near the two endpoints can increase the interval discrepancy. -/
lemma Ranked.increase (f : Ranked M F X) (g : Ranked M G Y)
    (h : ∀ a, 0 < a → a ≤ M → |X a - Y a| ≤ r) (x y : ℝ) :
    (F y - F x) - (G y - G x) ≤ (G (y + r) - G y) + (G x - G (x - r)) := by
  have hy := (g.shift_iff (r := r) f).mp
    (fun a ha hm => by linarith [(abs_le.mp (h a ha hm)).1]) y
  have hx := (f.shift_iff (r := r) g).mp
    (fun a ha hm => by linarith [(abs_le.mp (h a ha hm)).2]) (x - r)
  rw [sub_add_cancel] at hx
  linarith

/-- A uniform reference mass budget on windows of length r controls every
oriented interval, independently of the observed charge density. -/
lemma Ranked.interval_bound (f : Ranked M F X) (g : Ranked M G Y)
    (h : ∀ a, 0 < a → a ≤ M → |X a - Y a| ≤ r)
    (mass : ∀ z, G (z + r) - G z ≤ b) (x y : ℝ) :
    |(F y - F x) - (G y - G x)| ≤ 2 * b := by
  have aux (u v : ℝ) : (F v - F u) - (G v - G u) ≤ 2 * b := by
    have hu := mass (u - r)
    rw [sub_add_cancel] at hu
    linarith [f.increase g h u v, mass v]
  exact abs_le.mpr ⟨by linarith [aux y x], aux x y⟩

/-- Two unit atoms at 0 and 3 move inward by one unit. -/
private def atoms (u v x : ℝ) : ℝ := if x < u then 0 else if x < v then 1 else 2

private lemma rankedAtoms {u v : ℝ} (huv : u ≤ v) :
    Ranked 2 (atoms u v) (fun a => if a ≤ 1 then u else v) where
  bounds x := by unfold atoms; split_ifs <;> constructor <;> linarith
  cut a ha hm x := by
    unfold atoms
    split_ifs <;> constructor <;> intro h <;> linarith

/-- The coefficient two is attained with a unit shift and unit window budget. -/
lemma sharp :
    ∃ (F G X Y : ℝ → ℝ), Ranked 2 F X ∧ Ranked 2 G Y ∧
      (∀ a, 0 < a → a ≤ 2 → |X a - Y a| ≤ 1) ∧
      (∀ z, G (z + 1) - G z ≤ 1) ∧ (F 2 - F 0) - (G 2 - G 0) = 2 := by
  refine ⟨_, _, _, _, rankedAtoms (u := 1) (v := 2) (by linarith),
    rankedAtoms (u := 0) (v := 3) (by linarith), ?_, ?_, ?_⟩
  · intro a _ _
    split_ifs <;> exact abs_le.mpr (by constructor <;> linarith)
  · intro z
    unfold atoms
    split_ifs <;> linarith
  · norm_num [atoms]

/-! ## C. Common voltage -/

open Set VirtualCathode

/-- F is the observed cumulative charge and G the reference. Gauss is only
needed inside the gap. The rank maps themselves can extend past the electrodes. -/
structure VoltagePair (F G H E : ℝ → ℝ) (d : ℝ) : Prop where
  gap : 0 < d
  cont : Continuous (fun z => E z - H z)
  voltage : (∫ z in (0:ℝ)..d, E z - H z) = 0
  gauss : ∀ u ∈ Icc 0 d, ∀ v ∈ Icc 0 d,
    (E v - H v) - (E u - H u) = (G v - G u) - (F v - F u)

variable {s : Shape} {k d w : ℝ} {x a y c E H : ℝ → ℝ}

lemma Ranked.field_bound (f : Ranked M F X) (g : Ranked M G Y)
    (pair : VoltagePair F G H E d)
    (move : ∀ i, 0 < i → i ≤ M → |X i - Y i| ≤ r)
    (mass : ∀ z, G (z + r) - G z ≤ b) (hw : w ∈ Icc 0 d) :
    |E w - H w| ≤ 2 * b := by
  obtain ⟨u,hu,h⟩ := Singular.sample pair.gap pair.cont pair.voltage
  have e := pair.gauss u hu w hw
  rw [h, sub_zero] at e
  rw [e, abs_sub_comm]
  exact f.interval_bound g move mass u w

/-- Cubic tracking in terms of the reference concentration at the transport radius. -/
lemma Ranked.turn (f : Ranked M F X) (g : Ranked M G Y)
    (pair : VoltagePair F G H E d) (ref : Reference s k d x a y c E)
    (move : ∀ i, 0 < i → i ≤ M → |X i - Y i| ≤ r)
    (mass : ∀ z, G (z + r) - G z ≤ b) (hw : w ∈ Icc 0 d) (zero : H w = 0) :
    6*k^4*|w - x s.l| ≤ (2*b)^3 := by
  have e := f.field_bound g pair move mass hw
  rw [zero, sub_zero] at e
  exact (inverse ref hw).trans (pow_le_pow_left₀ (abs_nonneg _) e 3)

/-- Strict margins at both electrodes guarantee at least one interior zero. -/
lemma Ranked.interior_turn (f : Ranked M F X) (g : Ranked M G Y)
    (pair : VoltagePair F G H E d) (ref : Reference s k d x a y c E)
    (move : ∀ i, 0 < i → i ≤ M → |X i - Y i| ≤ r)
    (mass : ∀ z, G (z + r) - G z ≤ b) (ch : ContinuousOn H (Icc 0 d))
    (lo : 2*b < a s.l) (hi : 2*b < c s.u) :
    ∃ w ∈ Ioo 0 d, H w = 0 ∧ 6*k^4*|w - x s.l| ≤ (2*b)^3 := by
  have l := ref.left s.l (right_mem_Icc.mpr s.hl.le)
  have h := ref.right s.u (right_mem_Icc.mpr s.hu.le)
  rw [sub_self] at l
  rw [ref.join.gap] at h
  have hd := pair.gap.le
  have neg : H 0 < 0 := by
    linarith [(abs_le.mp (f.field_bound g pair move mass (left_mem_Icc.mpr hd))).1]
  have pos : 0 < H d := by
    linarith [(abs_le.mp (f.field_bound g pair move mass (right_mem_Icc.mpr hd))).2]
  obtain ⟨z,hz,e⟩ := intermediate_value_Icc hd ch
    (show (0:ℝ) ∈ Icc (H 0) (H d) from ⟨neg.le,pos.le⟩)
  exact ⟨z,⟨hz.1.lt_of_ne (fun v => neg.ne (v ▸ e)),
    hz.2.lt_of_ne (fun v => pos.ne' (v ▸ e))⟩,e,f.turn g pair ref move mass hz e⟩

end TwoStream.Charge
