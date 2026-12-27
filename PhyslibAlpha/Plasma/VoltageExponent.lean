/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.FreeOffset
import Mathlib.Tactic.Positivity

/-!
# Optimal linear exponent under common voltage
The compact pulse belongs to the covering flow class on a fixed window of labels.

## i. Overview

Use the entire interval from minus five to four. This includes every
particle in the gap during the unit time slab. The upper estimate and
the lower obstruction therefore use the same global label norm.
The worst case already occurs within the matched offset subclass.

## ii. Key results

* `slab` verifies the covering and dynamical hypotheses.
* `sharpVoltage` rules out all uniform superlinear moduli in this class.

## iii. Table of contents

- A. Covering the gap
- B. Sharpness

## iv. References

FreeOffset gives the upper estimate and PulseOptimality supplies the pulse.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Pulse
open Set Rank

/-! ## A. Covering the gap -/

variable {δ t : ℝ}

lemma increasing (h : small δ) (ht : t ∈ Icc (0:ℝ) 1) : Monotone (E δ t) := by
  intro x y l
  obtain ⟨u,rfl⟩ := onto δ ht x
  obtain ⟨w,rfl⟩ := onto δ ht y
  rw [gauss h ht,gauss h ht]
  exact mul_le_mul_of_nonneg_left ((ordered h ht).le_iff_le.mp l) two_pos.le

lemma slab (h : small δ) :
    Slab (-5) 4 (128/3) 1 (fun u => -u) (path δ) (speed δ) (E δ) := by
  have ce : Continuous bump :=
    continuous_iff_continuousAt.mpr fun a => (db a).continuousAt
  constructor
  · constructor
    · intro u hu a _ b _ l
      exact ordered h hu (add_lt_add_left l u)
    · intro u hu a _
      rw [path,gauss h hu,sub_neg_eq_add]
    · exact fun u hu a _ => (motion h hu a).1
    · exact fun u hu a _ => (motion h hu a).2
  · intro u hu
    refine ⟨fieldContinuous h hu,increasing h hu,?_,?_⟩
    · intro x hx
      obtain ⟨z,rfl⟩ := onto δ hu x
      have e := edges δ hu
      have l := (ordered h hu).le_iff_le.mp (e.1.trans_le hx.1)
      have r := (ordered h hu).le_iff_le.mp (hx.2.trans_eq e.2.1.symm)
      exact ⟨z-u,⟨by linarith [hu.2],by linarith [hu.1]⟩,by rw [path,sub_add_cancel]⟩
    · intro i _
      rw [path,gauss h hu,sub_neg_eq_add]
  · simp only [path,X,add_sub_cancel_right]
    have cp : Continuous (fun z : ℝ × ℝ =>
        64/3 + (z.2+z.1)^3/3 + δ*z.1*bump z.2) :=
      (continuous_const.add (((continuous_snd.add continuous_fst).pow 3).div_const 3)).add
        ((continuous_const.mul continuous_fst).mul (ce.comp continuous_snd))
    exact cp.continuousOn

lemma equalVoltage (h : small δ) : sameDrive (128/3) 1 (E 0) (E δ) :=
  fun _ ht => (voltage baseline ht).trans (voltage h ht).symm

/-! ## B. Sharpness -/

/-- The moving zero has an explicit linear upper bound at time one. -/
lemma pulseUpper (h : small δ) {ε : ℝ}
    (hv : ∀ a ∈ Icc (-5:ℝ) 4, |speed δ a 0 - speed 0 a 0| ≤ ε) :
    |X δ 1 0 - radius shape.l| ≤ max (128/3) (1+1^6/(6*(Real.sqrt 2)^4)) *
      (ε * Real.exp 1) := by
  have ht : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have ref := reference
  have z : E 0 1 = E 0 0 := funext (stationary 1)
  rw [← z] at ref
  have l := linearBound (slab baseline) (slab h) (by norm_num) (equalVoltage h)
    (c := 1) (by norm_num) (p := 0) (v := ε)
    (fun a _ => by simp [path,X]) (fun a ha => (abs_sub_comm _ _).trans_le (hv a ha))
    ht zero_le_one ref (Ioo_subset_Icc_self (interiorZero h ht))
    ((uniqueZero h ht _).mpr rfl)
  simpa only [one_mul,zero_add] using l

/-- No uniform larger exponent works, even with the extra restrictions
of a fixed reference, identical initial positions and matching electrode speeds. -/
lemma sharpVoltage {α η : ℝ} (ha : 1 < α) (K : ℝ) (he : 0 < η) :
    ∃ δ ε : ℝ, small δ ∧ 0 < ε ∧ ε < η ∧
      Slab (-5) 4 (128/3) 1 (fun u => -u) (path δ) (speed δ) (E δ) ∧
      sameDrive (128/3) 1 (E 0) (E δ) ∧
      (∀ a ∈ Icc (-5:ℝ) 4, path δ a 0 = path 0 a 0 ∧
        |speed δ a 0 - speed 0 a 0| ≤ ε) ∧
      (∀ u ∈ Icc (0:ℝ) 1, speed δ (-4-u) u = 16 ∧ speed δ (4-u) u = 16) ∧
      ∃ w ∈ Ioo 0 (128/3), E δ 1 w = 0 ∧ K * ε ^ α < |w - radius shape.l| := by
  obtain ⟨u,ε,h,p,l,_,v,_,_,z⟩ := optimal ha K he
  have ht : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  exact ⟨u,ε,h,p,l,slab h,equalVoltage h,fun a _ => ⟨by simp [path,X],v a⟩,
    fun t ht => (edges u ht).2.2,X u 1 0,interiorZero h ht,(uniqueZero h ht _).mpr rfl,z⟩

end TwoStream.Pulse
