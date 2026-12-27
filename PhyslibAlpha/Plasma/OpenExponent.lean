/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.OpenZero
public import PhyslibAlpha.Plasma.VoltageExponent
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal exponent with through flow

## i. Overview

The active interval slides left by one label in unit time. Particles
enter at the left electrode and escape at the right. The incoming
speeds agree exactly, yet the interior zero moves linearly.

## ii. Key results

* `livePulse` restricts the dynamics to the occupied gap.
* `openSharp` excludes every larger uniform displacement exponent.

## iii. Table of contents

- A. Active characteristics
- B. Optimality

## iv. References

VoltageExponent provides the pulse and the obstruction.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Pulse
open Set Rank

/-! ## A. Active characteristics -/

def inlet (u : ℝ) := -4-u

def outlet (u : ℝ) := 4-u

variable {δ : ℝ}

lemma livePulse (h : small δ) :
    OpenFlow inlet outlet (128/3) 1 (fun u => -u) (path δ) (speed δ) (E δ) := by
  constructor
  · intro u hu
    refine ⟨fieldContinuous h hu,increasing h hu,?_,?_⟩
    · intro x hx
      obtain ⟨z,rfl⟩ := onto δ hu x
      have e := edges δ hu
      have l := (ordered h hu).le_iff_le.mp (e.1.trans_le hx.1)
      have r := (ordered h hu).le_iff_le.mp (hx.2.trans_eq e.2.1.symm)
      exact ⟨z-u,⟨by unfold inlet; linarith,by unfold outlet; linarith⟩,
        by rw [path,sub_add_cancel]⟩
    · intro i _
      rw [path,gauss h hu,sub_neg_eq_add]
  · intro u hu i hi
    obtain ⟨l,r⟩ := hi
    unfold inlet at l
    unfold outlet at r
    have e := edges δ hu
    exact ⟨e.1.symm.trans_le ((ordered h hu).monotone (show -4 ≤ i+u by linarith)),
      ((ordered h hu).monotone (show i+u ≤ 4 by linarith)).trans_eq e.2.1⟩
  · exact fun u hu i _ => (motion h hu i).1
  · exact fun u hu i _ => (motion h hu i).2

lemma boundaryData (δ : ℝ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    path δ (inlet u) u = 0 ∧ path δ (outlet u) u = 128/3 ∧
    speed δ (inlet u) u = 16 ∧ speed δ (outlet u) u = 16 := by
  simp only [path,inlet,outlet,sub_add_cancel]
  exact edges δ hu

lemma incoming (h : small δ) {ε : ℝ}
    (vel : ∀ i ∈ Icc (inlet 0) (outlet 0), |speed δ i 0 - speed 0 i 0| ≤ ε) :
    Traces inlet outlet (128/3) 1 0 ε (path 0) (speed 0) (path δ) (speed δ) := by
  refine fromBoundary (livePulse baseline) (livePulse h) (by norm_num)
    (continuous_const.sub continuous_id').continuousOn
    (continuous_const.sub continuous_id').continuousOn le_rfl ?_ ?_
  · intro i hi
    exact ⟨by simp [path,X],(abs_sub_comm _ _).trans_le (vel i hi)⟩
  · intro u hu i hi
    have z := boundaryData 0 hu
    have e := boundaryData δ hu
    have pos := (abs_nonneg _).trans (vel 0 (by norm_num [inlet,outlet]))
    rcases hi with rfl | rfl
    · simpa [z.2.2.1,e.2.2.1] using pos
    · simpa [z.2.2.2,e.2.2.2] using pos

/-! ## B. Optimality -/

lemma openUpper (h : small δ) {ε : ℝ}
    (vel : ∀ i ∈ Icc (inlet 0) (outlet 0), |speed δ i 0 - speed 0 i 0| ≤ ε) :
    |X δ 1 0 - radius shape.l| ≤ max (128/3) (1+1^6/(6*(Real.sqrt 2)^4)) *
      (ε * Real.exp 1) := by
  have ht : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have ref := reference
  have z : E 0 1 = E 0 0 := funext (stationary 1)
  rw [← z] at ref
  have rate : ∀ u ∈ Icc (0:ℝ) 1, 2*(outlet u-inlet u)/(128/3) ≤ (1:ℝ)^2 := by
    intro u _
    unfold inlet outlet
    linarith
  have l := openLinear (livePulse baseline) (livePulse h) (by norm_num) (equalVoltage h)
    rate (incoming h vel) ht zero_le_one ref (Ioo_subset_Icc_self (interiorZero h ht))
    ((uniqueZero h ht _).mpr rfl)
  simpa only [one_mul,zero_add] using l

/-- Arbitrarily small entry budgets defeat any superlinear estimate
even with constant incoming and outgoing speeds and fixed gap. -/
lemma openSharp {α η : ℝ} (ha : 1 < α) (K : ℝ) (he : 0 < η) :
    ∃ δ ε : ℝ, small δ ∧ 0 < ε ∧ ε < η ∧
      OpenFlow inlet outlet (128/3) 1 (fun u => -u) (path δ) (speed δ) (E δ) ∧
      sameDrive (128/3) 1 (E 0) (E δ) ∧
      Traces inlet outlet (128/3) 1 0 ε (path 0) (speed 0) (path δ) (speed δ) ∧
      (∀ u ∈ Icc (0:ℝ) 1, path δ (inlet u) u = 0 ∧ path δ (outlet u) u = 128/3 ∧
        speed δ (inlet u) u = 16 ∧ speed δ (outlet u) u = 16) ∧
      ∃ w ∈ Ioo 0 (128/3), E δ 1 w = 0 ∧ K * ε ^ α < |w - radius shape.l| := by
  obtain ⟨u,ε,h,p,l,_,v,_,_,z⟩ := optimal ha K he
  have ht : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  exact ⟨u,ε,h,p,l,livePulse h,equalVoltage h,incoming h (fun i _ => v i),
    fun _ hu => boundaryData u hu,
    X u 1 0,interiorZero h ht,(uniqueZero h ht _).mpr rfl,z⟩

end TwoStream.Pulse
