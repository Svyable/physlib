/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.MirrorSheet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cubic absorption at both electrodes
An explicit ordered sheet starts inside the gap and develops cubic contact.

## i. Overview

Time runs from zero to one half. The free sheet is a symmetric cubic
plus a linear correction whose second time derivative is the centered
label. A positive perturbation advances the arrival at both electrodes.

## ii. Key results

* `flow` proves the full absorbing dynamics at common zero voltage.
* `loss_identity` relates the final loss to the initial perturbation.

## iii. Table of contents

- A. Free motion
- B. Absorption
- C. Boundary loss

## iv. References

MirrorSheet supplies the symmetric electrostatic construction.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Charge.Mirror
open Set

/-! ## A. Free motion -/

/-- Cubic on each half, odd about the central label. -/
def mode (i : ℝ) := (min i 1)^3 - (min (2-i) 1)^3

/-- Unstopped position with centered acceleration. -/
def path (e t i : ℝ) :=
  1 + (1/2+t+e)*mode i + (t-1/2)^2/2*(i-1)

/-- Velocity before clipping. -/
def speed (t i : ℝ) := mode i + (t-1/2)*(i-1)

/-- Left loss, equal by symmetry to the right loss. -/
def loss (e t : ℝ) := cut (path e t) 0

variable {e t s i : ℝ}

lemma lower (h : i ≤ 1) : mode i = i^3-1 := by
  rw [mode,min_eq_left h,min_eq_right (by linarith : 1 ≤ 2-i),one_pow]

lemma reflect (i : ℝ) : mode (2-i) = -mode i := by
  rw [mode,sub_sub_cancel,mode,neg_sub]

private lemma ordered : StrictMonoOn mode (Icc 0 2) := by
  intro i hi j hj ij
  rcases le_total j 1 with h | h
  · rw [lower h,lower (ij.le.trans h)]
    exact sub_lt_sub_right (pow_lt_pow_left₀ ij hi.1 (by decide : 3 ≠ 0)) _
  have r (x : ℝ) (hx : 1 ≤ x) : mode x = 1-(2-x)^3 := by
    rw [mode,min_eq_right hx,min_eq_left (by linarith : 2-x ≤ 1),one_pow]
  rw [r j h]
  rcases le_total 1 i with k | k
  · rw [r i k]
    exact sub_lt_sub_left (pow_lt_pow_left₀ (by linarith : 2-j < 2-i)
      (sub_nonneg.mpr hj.2) (by decide : 3 ≠ 0)) _
  rw [lower k]
  have a := pow_le_pow_left₀ hi.1 k 3
  have b := pow_le_pow_left₀ (sub_nonneg.mpr hj.2) (by linarith : 2-j ≤ 1) 3
  rcases k.eq_or_lt with eq | lt
  · linarith [pow_lt_pow_left₀ (by linarith : 2-j < 1) (sub_nonneg.mpr hj.2)
      (by decide : 3 ≠ 0)]
  linarith [pow_lt_pow_left₀ lt hi.1 (by decide : 3 ≠ 0)]

private lemma joint (e : ℝ) : Continuous (fun z : ℝ × ℝ => path e z.1 z.2) := by
  unfold path mode
  fun_prop

lemma free (he : 0 ≤ e) (ht : 0 ≤ t) : Free (path e t) := by
  refine ⟨(joint e).comp (continuous_const.prodMk continuous_id),?_,?_⟩
  · intro i hi j hj ij
    unfold path
    exact add_lt_add_of_lt_of_le
      (add_lt_add_right (mul_lt_mul_of_pos_left (ordered hi hj ij) (by positivity)) _)
      (mul_le_mul_of_nonneg_left (sub_le_sub_right ij.le _) (by positivity))
  · intro i
    rw [path,reflect,path]
    ring

private lemma outward (hi : i ∈ Icc (0:ℝ) 1) (hs : 0 ≤ s) (st : s ≤ t) :
    path e t i ≤ path e s i := by
  have h := mul_nonneg (sub_nonneg.mpr hi.2)
    (show 0 ≤ i^2+i+1/2+(s+t)/2 by have := hi.1; have := hs.trans st; positivity)
  unfold path
  rw [lower hi.2]
  linarith [mul_nonneg (sub_nonneg.mpr st) h]

lemma increasing (he : 0 ≤ e) (hs : 0 ≤ s) (st : s ≤ t) : loss e s ≤ loss e t := by
  obtain ⟨a,b⟩ := bounds (free he hs)
  rcases a.eq_or_lt with eq | lt
  · exact eq.ge.trans (bounds (free he (hs.trans st))).1
  have j := show cut (path e s) 0 ∈ Ioc (0:ℝ) 2 from ⟨lt,by linarith⟩
  exact (at_cut (free he (hs.trans st)) j).mp
    ((outward ⟨a,b.le⟩ hs st).trans ((at_cut (free he hs) j).mpr le_rfl))

/-! ## B. Absorption -/

private lemma pathDeriv (e t i : ℝ) : HasDerivAt (fun z => path e z i) (speed t i) t := by
  have h := hasDerivAt_id' t
  unfold path speed
  convert ((((h.const_add (1/2)).add_const e).mul_const (mode i)).const_add 1).fun_add
    ((((h.sub_const (1/2)).pow 2).div_const 2).mul_const (i-1)) using 1
  simp

private lemma speedDeriv (t i : ℝ) :
    HasDerivAt (fun z => speed z i) (i-1) t := by
  have a :=
    (((hasDerivAt_id' t).sub_const (1/2)).mul_const (i-1)).const_add (mode i)
  rw [one_mul] at a
  exact a

lemma strict (he : 0 ≤ e) (ht : 0 ≤ t) :
    StrictMonoOn (clip (path e t)) (Icc (loss e t) (2-loss e t)) := by
  have a := free he ht
  have b : 0 ≤ loss e t := (bounds a).1
  intro i hi j hj lt
  rw [live a hi,live a hj]
  exact a.order ⟨b.trans hi.1,by linarith [hi.2]⟩ ⟨b.trans hj.1,by linarith [hj.2]⟩ lt

/-- The stopped family satisfies the prefix equations including the incoming velocity. -/
lemma flow (he : 0 ≤ e) :
    Absorbing 2 2 (1/2) (fun _ => 0) (loss e) (fun t => 2-loss e t)
      (fun t => rank (path e t)) (fun t => clip (path e t)) speed
      (fun t => field (path e t)) := by
  intro T hT
  have sub (j : ℝ) (hj : j ∈ Icc (loss e T) (2-loss e T)) (s : ℝ) (hs : s ∈ Icc 0 T) :
      j ∈ Icc (loss e s) (2-loss e s) :=
    ⟨(increasing he hs.1 hs.2).trans hj.1,
      hj.2.trans (sub_le_sub_left (increasing he hs.1 hs.2) _)⟩
  refine ⟨fun _ ht => sheet (free he ht.1),fun _ ha _ _ le => increasing he ha.1 le,
    fun _ ha _ _ le => sub_le_sub_left (increasing he ha.1 le) _,
    fun _ ht => strict he ht.1,
    (continuous_const.max (continuous_const.min (joint e))).continuousOn,?_,?_⟩
  · intro i hi t ht
    exact (pathDeriv e t i).hasDerivWithinAt.congr
      (fun s hs => live (free he hs.1) (sub i hi s hs)) (live (free he ht.1) (sub i hi t ht))
  · intro i hi t ht
    have f := free he ht.1
    have z : field (path e t) 0 = loss e t-1 := by norm_num [field,rank,loss]
    rw [(sheet f).field (strict he ht.1) (sub i hi t ht),z]
    unfold loss
    convert (speedDeriv t i).hasDerivWithinAt using 1
    ring

/-! ## C. Boundary loss -/

lemma initial (he : 0 ≤ e) (small : e ≤ 1/4) : loss e 0 = 0 := by
  have f := free he (le_refl (0:ℝ))
  obtain ⟨a,b⟩ := bounds f
  refine le_antisymm (le_of_not_gt fun lt => ?_) a
  have j : cut (path e 0) 0 ∈ Ioc (0:ℝ) 2 := ⟨lt,by linarith⟩
  have x := (at_cut f j).mpr le_rfl
  have y := f.order (left_mem_Icc.mpr (by norm_num)) ⟨a,j.2⟩ lt
  rw [path,lower (by norm_num : (0:ℝ) ≤ 1)] at y
  linarith

lemma loss_identity (he : 0 ≤ e) :
    (1+e)*loss e (1/2)^3 = e := by
  have f := free he (by norm_num : (0:ℝ) ≤ 1/2)
  obtain ⟨a,b⟩ := bounds f
  have root : path e (1/2) (loss e (1/2)) = 0 := by
    have z : path e (1/2) 0 ≤ 0 := by
      rw [path,lower (by norm_num : (0:ℝ) ≤ 1)]
      linarith
    have w : path e (1/2) 1 = 1 := center f
    obtain ⟨k,hk,eq⟩ := intermediate_value_Icc (zero_le_one' ℝ) f.cont.continuousOn
      (show (0:ℝ) ∈ Icc (path e (1/2) 0) (path e (1/2) 1) from
        ⟨z,zero_le_one.trans_eq w.symm⟩)
    have kt : k ∈ Icc (0:ℝ) 2 := ⟨hk.1,by linarith [hk.2]⟩
    have ge : k ≤ cut (path e (1/2)) 0 := by
      rcases hk.1.eq_or_lt with h | h
      · exact h.ge.trans a
      exact (at_cut f ⟨h,kt.2⟩).mp eq.le
    have le : cut (path e (1/2)) 0 ≤ k := by
      rcases a.eq_or_lt with h | h
      · exact h.ge.trans hk.1
      exact (f.order.le_iff_le ⟨a,by linarith⟩ kt).mp
        (((at_cut f ⟨h,by linarith⟩).mpr le_rfl).trans_eq eq.symm)
    rw [loss,le_antisymm le ge,eq]
  rw [path,lower (show loss e (1/2) ≤ 1 from b.le)] at root
  linarith

end TwoStream.Charge.Mirror
