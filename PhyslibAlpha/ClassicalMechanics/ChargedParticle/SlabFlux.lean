/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.FirstTurn
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Wall contact in a nonuniform magnetic slab

The accumulated transverse impulse determines the first outward excursion exactly.

## i. Overview

Take the signed gyrofrequency to be b + 3 c X² with positive b and nonnegative c.
Its spatial integral from the launch plane is b X + c X³. For a normal launch
with initial transverse speed V, a wall at R is reached exactly when this integral
at R is at most V. In particular, equality means contact with zero normal velocity.

A trajectory with a larger frequency along the outward leg accumulates at least
as much impulse. That comparison still works when the field depends on time and
on the other coordinates. The resulting bound is sharp because the reference
profile realizes equality at its first stop.

## ii. Key results

- `TransverseMotion.slab_bound` bounds the impulse for any dominating profile.
- `TransverseMotion.slab_contact_iff` characterizes actual contact for the reference field.

## iii. Table of contents

- A. Slab profile
- B. Outward excursion

## iv. References

* The dynamics and turning-time comparison are in `ChargedParticle.TransverseMotion`.
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.ChargedParticle

open Real Set

/-!

## A. Slab profile

-/

/-- Magnetic flux per unit length times charge divided by mass for the quadratic profile. -/
def slabFlux (b c r : ℝ) : ℝ := b * r + c * r ^ 3

variable {b c : ℝ}

/-- The derivative is the signed gyrofrequency at the given position. -/
lemma slabFlux_deriv (b c r : ℝ) :
    HasDerivAt (slabFlux b c) (b + 3 * c * r ^ 2) r := by
  refine ((hasDerivAt_const_mul (x := r) b).add
    (((hasDerivAt_id' r).fun_pow 3).const_mul c)).congr_deriv ?_
  ring

/-- Positive minimum gyrofrequency orders positions by accumulated impulse. -/
lemma slabFlux_strictMono (hb : 0 < b) (hc : 0 ≤ c) : StrictMono (slabFlux b c) := by
  apply strictMono_of_deriv_pos
  intro r
  rw [(slabFlux_deriv b c r).deriv]
  positivity

/-!

## B. Outward excursion

-/

namespace TransverseMotion

variable {Ω X U W : ℝ → ℝ} {T : ℝ}

/-- The reference impulse cannot exceed the launch speed on any outward leg
where the actual frequency dominates the reference. -/
lemma slab_bound (h : TransverseMotion Ω X U W) (hx : X 0 = 0) (hw : W 0 = 0)
    (hu : 0 ≤ U 0) (ht : 0 ≤ T) (hv : ∀ t ∈ Icc 0 T, 0 ≤ U t)
    (ho : ∀ t ∈ Icc 0 T, b + 3 * c * X t ^ 2 ≤ Ω t) :
    slabFlux b c (X T) ≤ U 0 := by
  let f := fun t => W t + slabFlux b c (X t)
  have hd (t : ℝ) : HasDerivAt f ((b + 3 * c * X t ^ 2 - Ω t) * U t) t := by
    refine ((h.second t).add ((slabFlux_deriv b c (X t)).comp t (h.position t))).congr_deriv ?_
    ring
  have hf : Differentiable ℝ f := fun t => (hd t).differentiableAt
  have ha : AntitoneOn f (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hf.continuous.continuousOn
      hf.differentiableOn (fun r hr => ?_)
    have hm := interior_subset hr
    rw [(hd r).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ho r hm)) (hv r hm)
  have he := ha (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have hz : f 0 = 0 := by simp [f, hx, hw, slabFlux]
  rw [hz] at he
  have hs := h.speed_sq T 0
  rw [hw] at hs
  have hn : -W T ≤ U 0 := by
    apply le_trans (neg_le_abs (W T))
    rw [← sq_le_sq₀ (abs_nonneg _) hu, sq_abs]
    linarith [sq_nonneg (U T)]
  dsimp only [f] at he
  linarith

/-- At the first turn of the reference orbit the entire launch speed has
been converted into magnetic impulse. -/
lemma slab_turn (h : TransverseMotion Ω X U W) (hx : X 0 = 0) (hw : W 0 = 0)
    (hu : 0 < U 0) (hb : 0 < b) (hc : 0 ≤ c)
    (ho : ∀ t, Ω t = b + 3 * c * X t ^ 2) (ht : FirstTurn U T) :
    slabFlux b c (X T) = U 0 := by
  have hv (r : ℝ) (hr : r ∈ Icc 0 T) : 0 ≤ U r := by
    rcases hr.2.eq_or_lt with e | e
    · rw [e, ht.2.1]
    · exact (ht.2.2 r ⟨hr.1, e⟩).le
  have hn := h.nonpositive_second hw (fun r _ => by rw [ho]; positivity) hv
    T (right_mem_Icc.mpr ht.1.le)
  have he := h.flux_integral (F := slabFlux b c)
    (fun t => by rw [ho]; exact slabFlux_deriv _ _ _) T 0
  have hs := h.speed_sq T 0
  rw [ht.2.1, hw] at hs
  have hz : slabFlux b c (X 0) = 0 := by simp [hx, slabFlux]
  rw [hw, hz] at he
  have hv0 : -W T = U 0 := by
    rw [← sq_eq_sq₀ (neg_nonneg.mpr hn) hu.le, neg_sq]
    simpa using hs
  linarith

/-- The first outward leg touches a nonnegative wall exactly when its impulse
does not exceed the initial transverse speed. -/
lemma slab_contact_iff (h : TransverseMotion Ω X U W) (hx : X 0 = 0) (hw : W 0 = 0)
    (hu : 0 < U 0) (hb : 0 < b) (hc : 0 ≤ c)
    (ho : ∀ t, Ω t = b + 3 * c * X t ^ 2) (ht : FirstTurn U T) {R : ℝ} (hr : 0 ≤ R) :
    (∃ r ∈ Icc 0 T, X r = R) ↔ slabFlux b c R ≤ U 0 := by
  rw [← h.slab_turn hx hw hu hb hc ho ht, (slabFlux_strictMono hb hc).le_iff_le]
  constructor
  · rintro ⟨r, hm, rfl⟩
    exact (h.strictMonoOn_firstTurn ht).monotoneOn hm (right_mem_Icc.mpr ht.1.le) hm.2
  · intro he
    have hd : Continuous X :=
      continuous_iff_continuousAt.mpr fun t => (h.position t).continuousAt
    exact intermediate_value_Icc ht.1.le hd.continuousOn ⟨hx.le.trans hr, he⟩

end TransverseMotion

end ClassicalMechanics.ChargedParticle
