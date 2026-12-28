/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.ChargeTransport
import Mathlib.Tactic.Positivity

/-!
# Displacement from integrated charge transport
A joined cold reference converts propagated field errors into cubic position errors.

## i. Overview

The first estimate uses a signed phase transport identity and finite force response.
The second uses only interval charge conservation, paying for the oscillation of
time integrated current. Neither argument evaluates spatial density at reversal.

## ii. Key results

* `initialData` controls all competing zeros by initial phase charge.
* `current` allows singular velocity measures with measured current traces.

## iii. Table of contents

- A. Inverse field
- B. Kinetic propagation
- C. Current traces

## iv. References

The branch comparison follows SingularTracking. ChargeTransport gives the phase estimate.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Charge
open Set MeasureTheory Real VirtualCathode Singular

/-! ## A. Inverse field -/

variable {s : Shape} {k d T L t : ℝ} {x a y b E H : ℝ → ℝ}

/-- The reference field in outward coordinates on both sides. -/
structure Reference (s : Shape) (k d : ℝ) (x a y b E : ℝ → ℝ) : Prop where
  join : Joined s k d x a y b
  left : ∀ u ∈ Icc 0 s.l, E (x s.l - x u) = -a u
  right : ∀ u ∈ Icc 0 s.u, E (x s.l + y u) = b u

lemma inverse (ref : Reference s k d x a y b E) {w : ℝ} (hw : w ∈ Icc 0 d) :
    6*k^4*|w - x s.l| ≤ |E w|^3 := by
  obtain ⟨h,left,right⟩ := ref
  rcases le_total w (x s.l) with l | l
  · obtain ⟨u,hu,v⟩ := intermediate_value_Icc s.hl.le h.left.cx
      (show x s.l - w ∈ Icc (x 0) (x s.l) from
        ⟨by rw [h.left.origin]; exact sub_nonneg.mpr l, sub_le_self _ hw.1⟩)
    have z := cubic h.left rfl hu
    rw [h.traces.1,zero_pow (by decide : 3 ≠ 0),sub_zero] at z
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr l),← v,
      show w = x s.l - x u by linarith, left u hu,abs_neg,← abs_pow]
    have kq := le_mul_of_one_le_left h.right.amplitude.le s.hq
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ h.right.amplitude.le kq 4) (by norm_num : (0:ℝ) ≤ 6))
      (show 0 ≤ x u by linarith)).trans (z.trans (le_abs_self _))
  · obtain ⟨u,hu,v⟩ := intermediate_value_Icc s.hu.le h.right.cx
      (show w - x s.l ∈ Icc (y 0) (y s.u) from
        ⟨by rw [h.right.origin]; exact sub_nonneg.mpr l, by linarith [h.gap,hw.2]⟩)
    have z := cubic h.right rfl hu
    rw [h.traces.2,zero_pow (by decide : 3 ≠ 0),sub_zero] at z
    rw [abs_of_nonneg (sub_nonneg.mpr l),← v,
      show w = x s.l + y u by linarith, right u hu,← abs_pow]
    exact z.trans (le_abs_self _)

/-! ## B. Kinetic propagation -/

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {p : Ω → ℝ}
variable {G : ℝ → ℝ → ℝ}

lemma initialData (ref : Reference s k d x a y b E) (hd : 0 < d)
    (law : Law ν p (fun u z => E z - G u z) T d L) (ht : t ∈ Icc 0 T)
    {w : ℝ} (hw : w ∈ Icc 0 d) (zero : G t w = 0) :
    6*k^4*|w - x s.l| ≤ (size ν p * exp (L*t))^3 := by
  have e := stability law hd ht hw
  rw [zero,sub_zero] at e
  exact (inverse ref hw).trans (pow_le_pow_left₀ (abs_nonneg _) e 3)

/-- Electrode margins ensure the estimate is nonvacuous. -/
lemma persists (ref : Reference s k d x a y b E) (hd : 0 < d)
    (law : Law ν p (fun u z => E z - G u z) T d L) (ht : t ∈ Icc 0 T)
    (cg : Continuous (G t)) (lo : size ν p * exp (L*t) < a s.l)
    (hi : size ν p * exp (L*t) < b s.u) :
    ∃ w ∈ Ioo 0 d, G t w = 0 ∧
      6*k^4*|w - x s.l| ≤ (size ν p * exp (L*t))^3 := by
  have l := ref.left s.l (right_mem_Icc.mpr s.hl.le)
  have r := ref.right s.u (right_mem_Icc.mpr s.hu.le)
  rw [sub_self] at l
  rw [ref.join.gap] at r
  have neg : G t 0 < 0 := by
    linarith [(abs_le.mp (stability law hd ht (left_mem_Icc.mpr hd.le))).1]
  have pos : 0 < G t d := by
    linarith [(abs_le.mp (stability law hd ht (right_mem_Icc.mpr hd.le))).2]
  obtain ⟨w,hw,z⟩ := intermediate_value_Icc hd.le cg.continuousOn
    (show (0:ℝ) ∈ Icc (G t 0) (G t d) from ⟨neg.le,pos.le⟩)
  exact ⟨w,⟨hw.1.lt_of_ne (fun e => neg.ne (e ▸ z)),
    hw.2.lt_of_ne (fun e => pos.ne' (e ▸ z))⟩,z,initialData ref hd law ht hw z⟩

/-! ## C. Current traces -/

/-- Q is the initial interval charge discrepancy and J the time integrated
current discrepancy. A spatially constant current offset cancels exactly. -/
lemma current (ref : Reference s k d x a y b E) (hd : 0 < d)
    (cf : Continuous (fun z => E z - H z)) (eq : (∫ z in (0:ℝ)..d, E z - H z) = 0)
    {Q : ℝ → ℝ → ℝ} {J : ℝ → ℝ} {ε η : ℝ}
    (balance : ∀ u ∈ Icc 0 d, ∀ v ∈ Icc 0 d,
      (E v - H v) - (E u - H u) = Q u v + (J u - J v))
    (initial : ∀ u ∈ Icc 0 d, ∀ v ∈ Icc 0 d, |Q u v| ≤ ε)
    (flux : ∀ u ∈ Icc 0 d, ∀ v ∈ Icc 0 d, |J u - J v| ≤ η)
    {w : ℝ} (hw : w ∈ Icc 0 d) (zero : H w = 0) :
    6*k^4*|w - x s.l| ≤ (ε + η)^3 := by
  obtain ⟨u,hu,e⟩ := sample hd cf eq
  have z := balance u hu w hw
  rw [zero,sub_zero,e,sub_zero] at z
  refine (inverse ref hw).trans (pow_le_pow_left₀ (abs_nonneg _) ?_ 3)
  rw [z]
  exact (abs_add_le _ _).trans (add_le_add (initial u hu w hw) (flux u hu w hw))

end TwoStream.Charge
