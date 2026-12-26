/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.TransverseMotion
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# First turn in an axial magnetic field

A positive lower bound on angular frequency gives a sharp upper bound on turning time.

## i. Overview

Launch along the first axis in the transverse plane. As long as the particle
moves outwards, the second velocity is nonpositive. Compare the velocity to
a reference direction rotating at the minimum frequency. The signed component
normal to this direction is nonincreasing up to the first turn or the reference
quarter period, whichever comes first. This forces a turn by the quarter period.

The frequency need only be bounded below along the trajectory for this long.
Constant frequency attains the time bound.

## ii. Key results

- `TransverseMotion.exists_firstTurn` bounds the first zero of the outward velocity.
- `TransverseMotion.uniform_firstTurn` realizes the bound at constant frequency.

## iii. Table of contents

- A. Comparison with a uniform rotation
- B. First turn and equality

## iv. References

* The equations are those of `ChargedParticle.TransverseMotion`.
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.ChargedParticle.TransverseMotion

open Real Set

variable {Ω X U W : ℝ → ℝ} {b T : ℝ}

/-!

## A. Comparison with a uniform rotation

-/

/-- Positive rotation on an outward leg drives the second velocity downwards. -/
lemma nonpositive_second (h : TransverseMotion Ω X U W)
    (hw : W 0 = 0) (ho : ∀ r ∈ Icc 0 T, 0 ≤ Ω r) (hu : ∀ r ∈ Icc 0 T, 0 ≤ U r) :
    ∀ r ∈ Icc 0 T, W r ≤ 0 := by
  have hd : Differentiable ℝ W := fun r => (h.second r).differentiableAt
  have ha : AntitoneOn W (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hd.continuous.continuousOn
      hd.differentiableOn (fun r hr => ?_)
    have hm := interior_subset hr
    rw [(h.second r).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ho r hm)) (hu r hm)
  intro r hr
  exact (ha (left_mem_Icc.mpr (hr.1.trans hr.2)) hr hr.1).trans_eq hw

private lemma turn_by_quarter (h : TransverseMotion Ω X U W)
    (hw : W 0 = 0) (hb : 0 < b) (ht : b * T = π / 2)
    (ho : ∀ r ∈ Icc 0 T, b ≤ Ω r) (hu : ∀ r ∈ Icc 0 T, 0 ≤ U r) :
    U T ≤ 0 := by
  have hT : 0 ≤ T := by
    apply nonneg_of_mul_nonneg_right _ hb
    rw [ht]
    positivity
  have hw' := h.nonpositive_second hw (fun r hr => hb.le.trans (ho r hr)) hu
  let f := fun r => U r * sin (b * r) + W r * cos (b * r)
  have hd (r : ℝ) : HasDerivAt f
      ((b - Ω r) * (U r * cos (b * r) - W r * sin (b * r))) r := by
    have ht' := hasDerivAt_const_mul (x := r) b
    refine (((h.first r).mul ((hasDerivAt_sin _).comp r ht')).add
      ((h.second r).mul ((hasDerivAt_cos _).comp r ht'))).congr_deriv ?_
    simp only [Function.comp_apply]
    ring
  have hf : Differentiable ℝ f := fun r => (hd r).differentiableAt
  have ha : AntitoneOn f (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hf.continuous.continuousOn
      hf.differentiableOn (fun r hr => ?_)
    have hm := interior_subset hr
    have hl := mul_nonneg hb.le hm.1
    have hh := (mul_le_mul_of_nonneg_left hm.2 hb.le).trans_eq ht
    rw [(hd r).deriv]
    refine mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ho r hm)) (sub_nonneg.mpr ?_)
    exact (mul_nonpos_of_nonpos_of_nonneg (hw' r hm)
      (sin_nonneg_of_nonneg_of_le_pi hl (by linarith [pi_pos]))).trans
        (mul_nonneg (hu r hm) (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hh⟩))
  have he := ha (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  simpa [f, ht, hw] using he

/-!

## B. First turn and equality

-/

/-- First stop in the first coordinate, including a stop exactly at the endpoint. -/
def FirstTurn (U : ℝ → ℝ) (t : ℝ) : Prop :=
  0 < t ∧ U t = 0 ∧ ∀ r ∈ Ico 0 t, 0 < U r

/-- The first stop occurs no later than a quarter period at the minimum frequency. -/
lemma exists_firstTurn (h : TransverseMotion Ω X U W) (hu : 0 < U 0) (hw : W 0 = 0)
    (hb : 0 < b) (ho : ∀ r ∈ Icc 0 (π / 2 / b), b ≤ Ω r) :
    ∃ t ≤ π / 2 / b, FirstTurn U t := by
  let T := π / 2 / b
  have hT : 0 ≤ T := by
    unfold T
    positivity
  have hc : Continuous U := continuous_iff_continuousAt.mpr fun r => (h.first r).continuousAt
  have hi {r : ℝ} (hr : 0 ≤ r) (hn : U r ≤ 0) : ∃ s ∈ Icc 0 r, U s = 0 :=
    intermediate_value_Icc' hr hc.continuousOn ⟨hn, hu.le⟩
  have hn : (Icc 0 T ∩ {r | U r = 0}).Nonempty := by
    by_cases hp : ∀ r ∈ Icc 0 T, 0 ≤ U r
    · exact hi hT (h.turn_by_quarter hw hb (mul_div_cancel₀ _ hb.ne') ho hp)
    · push Not at hp
      obtain ⟨r, hr, hn⟩ := hp
      obtain ⟨s, hs, he⟩ := hi hr.1 hn.le
      exact ⟨s, ⟨hs.1, hs.2.trans hr.2⟩, he⟩
  have hc' : IsCompact (Icc 0 T ∩ {r | U r = 0}) :=
    isCompact_Icc.inter_right (isClosed_eq hc continuous_const)
  obtain ⟨t, ht⟩ := hc'.exists_isLeast hn
  have hz : U t = 0 := ht.1.2
  have ht0 : 0 < t := by
    refine lt_of_le_of_ne ht.1.1.1 ?_
    intro he
    rw [← he] at hz
    exact hu.ne' hz
  refine ⟨t, ht.1.1.2, ht0, hz, ?_⟩
  intro r hr
  by_contra! hle
  obtain ⟨s, hs, he⟩ := hi hr.1 hle
  exact (hs.2.trans_lt hr.2).not_ge (ht.2 ⟨⟨hs.1, hs.2.trans (hr.2.le.trans ht.1.1.2)⟩, he⟩)

/-- The outward coordinate increases strictly up to and including the first stop. -/
lemma strictMonoOn_firstTurn (h : TransverseMotion Ω X U W) (ht : FirstTurn U T) :
    StrictMonoOn X (Icc 0 T) := by
  have hc : Continuous X := continuous_iff_continuousAt.mpr fun r => (h.position r).continuousAt
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn (fun r hr => ?_)
  rw [interior_Icc] at hr
  rw [(h.position r).deriv]
  exact ht.2.2 r ⟨hr.1.le, hr.2⟩

/-- Uniform cyclotron motion attains the turning-time bound. -/
lemma uniform_firstTurn (hb : 0 < b) :
    TransverseMotion (fun _ => b) (fun t => sin (b * t) / b)
      (fun t => cos (b * t)) (fun t => -sin (b * t)) ∧
    FirstTurn (fun t => cos (b * t)) (π / 2 / b) := by
  refine ⟨⟨fun t => ?_, fun t => ?_, fun t => ?_⟩, by positivity, ?_, fun r hr => ?_⟩
  · refine (((hasDerivAt_sin _).comp t (hasDerivAt_const_mul (x := t) b)).div_const b
      ).congr_deriv ?_
    rw [mul_div_cancel_right₀ _ hb.ne']
  · refine ((hasDerivAt_cos _).comp t (hasDerivAt_const_mul (x := t) b)).congr_deriv ?_
    ring
  · refine ((hasDerivAt_sin _).comp t (hasDerivAt_const_mul (x := t) b)).neg.congr_deriv ?_
    ring
  · dsimp only
    rw [mul_div_cancel₀ _ hb.ne', cos_pi_div_two]
  · refine cos_pos_of_mem_Ioo ⟨by linarith [mul_nonneg hb.le hr.1, pi_pos], ?_⟩
    rw [mul_comm]
    exact (lt_div_iff₀ hb).mp hr.2

end ClassicalMechanics.ChargedParticle.TransverseMotion
