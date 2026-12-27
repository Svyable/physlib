/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.ReferenceLoss
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric absorbing sheets
Turn a strictly ordered free map into zero-voltage data on the normalized gap.

## i. Overview

Reflection about label one fixes the recorded first moment, even after
clipping. The interior rank is the generalized inverse of the free map.

## ii. Key results

* `Mirror.sheet` constructs the Gauss and voltage data.
* `Mirror.live` identifies the free positions on the remaining labels.

## iii. Table of contents

- A. Rank
- B. Clipping
- C. Voltage

## iv. References

SheetGauss supplies the rank area identity.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Charge.Mirror
open Set MeasureTheory

/-! ## A. Rank -/

/-- Unit-centered sheet before absorption. -/
structure Free (X : ℝ → ℝ) : Prop where
  cont : Continuous X
  order : StrictMonoOn X (Icc 0 2)
  mirror : ∀ i, X (2-i) = 2-X i

/-- Last label at or below a free position, defaulting to zero. -/
def cut (X : ℝ → ℝ) (z : ℝ) := sSup (insert 0 {i ∈ Icc (0:ℝ) 2 | X i ≤ z})

variable {X : ℝ → ℝ} (f : Free X) {i z : ℝ}

include f

omit f in
/-- The generalized inverse also applies without the reflection condition. -/
lemma threshold (c : Continuous X) (o : StrictMonoOn X (Icc 0 2)) (z : ℝ) :
    cut X z ∈ Icc (0:ℝ) 2 ∧ (cut X z = 0 ∨ X (cut X z) ≤ z) ∧
    (z ≤ X 2 → z ≤ X (cut X z)) ∧
    ∀ i ∈ Ioc (0:ℝ) 2, X i ≤ z ↔ i ≤ cut X z := by
  have h : (0:ℝ) ≤ 2 := by norm_num
  have e : ∃ a ∈ Icc (0:ℝ) 2, (a = 0 ∨ X a ≤ z) ∧ (z ≤ X 2 → z ≤ X a) ∧
      ∀ j ∈ Icc (0:ℝ) 2, X j ≤ z → j ≤ a := by
    rcases le_total z (X 0) with l | l
    · exact ⟨0,left_mem_Icc.mpr h,Or.inl rfl,fun _ => l,
        fun _ hj hj' => (o.le_iff_le hj (left_mem_Icc.mpr h)).mp (hj'.trans l)⟩
    rcases le_total (X 2) z with u | u
    · exact ⟨2,right_mem_Icc.mpr h,Or.inr u,id,fun _ hj _ => hj.2⟩
    obtain ⟨a,ha,eq⟩ := intermediate_value_Icc h c.continuousOn
      (show z ∈ Icc (X 0) (X 2) from ⟨l,u⟩)
    exact ⟨a,ha,Or.inr eq.le,fun _ => eq.ge,
      fun _ hj hj' => (o.le_iff_le hj ha).mp (hj'.trans_eq eq.symm)⟩
  obtain ⟨a,ha,v,w,m⟩ := e
  have g : IsGreatest (insert 0 {i ∈ Icc (0:ℝ) 2 | X i ≤ z}) a := by
    refine ⟨v.imp_right (fun h => ⟨ha,h⟩),?_⟩
    rintro j (rfl | ⟨hj,t⟩)
    · exact ha.1
    exact m _ hj t
  unfold cut
  rw [g.csSup_eq]
  refine ⟨ha,v,w,fun j hj => ⟨m _ ⟨hj.1.le,hj.2⟩,fun ja => ?_⟩⟩
  exact (o.monotoneOn ⟨hj.1.le,hj.2⟩ ha ja).trans
    (v.resolve_left (hj.1.trans_le ja).ne')

lemma center : X 1 = 1 := by
  have e := f.mirror 1
  norm_num at e
  linarith

lemma bounds : 0 ≤ cut X 0 ∧ cut X 0 < 1 := by
  have e := threshold f.cont f.order 0
  exact ⟨e.1.1,lt_of_not_ge fun h => by
    have a := (e.2.2.2 1 (by constructor <;> norm_num)).mpr h
    linarith [center f]⟩

lemma at_cut (hi : i ∈ Ioc (0:ℝ) 2) : X i ≤ 0 ↔ i ≤ cut X 0 :=
  (threshold f.cont f.order 0).2.2.2 i hi

/-! ## B. Clipping -/

omit f in
/-- Record the electrode after absorption. -/
def clip (X : ℝ → ℝ) (i : ℝ) := max 0 (min 2 (X i))

/-- Charge rank including the recorded electrode atoms. -/
def rank (X : ℝ → ℝ) (z : ℝ) := if z < 0 then 0 else if z < 2 then cut X z else 2

/-- Interior field with the left trace used at the right electrode. -/
def field (X : ℝ → ℝ) (z : ℝ) := if z = 2 then 1-cut X 0 else rank X z-1

lemma live (hi : i ∈ Icc (cut X 0) (2-cut X 0)) : clip X i = X i := by
  obtain ⟨l,h⟩ := bounds f
  have a : 0 ≤ X (cut X 0) := (threshold f.cont f.order 0).2.2.1 (by
    linarith [center f,f.order (show (1:ℝ) ∈ Icc 0 2 by constructor <;> norm_num)
      (right_mem_Icc.mpr (by norm_num)) (by norm_num)])
  have b := f.order.monotoneOn
  have j : i ∈ Icc (0:ℝ) 2 := ⟨l.trans hi.1,by linarith [hi.2]⟩
  have x := a.trans (b (threshold f.cont f.order 0).1 j hi.1)
  have y := b j (show 2-cut X 0 ∈ Icc (0:ℝ) 2 from ⟨by linarith,by linarith⟩) hi.2
  rw [f.mirror] at y
  rw [clip,min_eq_right (by linarith : X i ≤ 2),max_eq_right x]

omit f in
/-- Clipping preserves the interior rank of any continuous ordered sheet. -/
lemma ranked (c : Continuous X) (o : StrictMonoOn X (Icc 0 2)) : Ranked 2 (rank X) (clip X) := by
  constructor
  · intro z
    unfold rank
    split_ifs <;> first | exact (threshold c o z).1 | norm_num
  intro i p q z
  unfold rank clip
  split_ifs with a b
  · exact iff_of_false (not_le_of_gt (a.trans_le (le_max_left _ _))) p.not_ge
  · rw [max_le_iff, and_iff_right (le_of_not_gt a),min_le_iff,
      or_iff_right b.not_ge]
    exact (threshold c o z).2.2.2 i ⟨p,q⟩
  · exact iff_of_true (max_le (le_of_not_gt a) ((min_le_left _ _).trans (le_of_not_gt b))) q

/-! ## C. Voltage -/

lemma sheet : Escape 2 2 0 (cut X 0) (2-cut X 0) (rank X) (clip X) (field X) := by
  have r := ranked f.cont f.order
  have c : Continuous (clip X) := continuous_const.max (continuous_const.min f.cont)
  have h : (0:ℝ) ≤ 2 := by norm_num
  have inside : MapsTo (clip X) (Icc 0 2) (Icc 0 2) := fun _ _ =>
    ⟨le_max_left _ _,max_le h (min_le_left _ _)⟩
  obtain ⟨l,u⟩ := bounds f
  have z : rank X 0 = cut X 0 := by norm_num [rank]
  refine ⟨r,c.measurable,inside,z,by linarith,by linarith,?_,?_,?_,?_⟩
  · intro i hi
    have w : X (2-i) ≤ 0 := by
      rcases hi.2.eq_or_lt with eq | lt
      · rw [eq,sub_self]
        have p := (threshold f.cont f.order 0).2.1.resolve_left (by linarith [hi.1])
        exact (f.order.monotoneOn (left_mem_Icc.mpr h) (threshold f.cont f.order 0).1 l).trans p
      exact (at_cut f ⟨by linarith,by linarith [hi.1]⟩).mpr (by linarith [hi.1])
    rw [f.mirror] at w
    rw [clip,min_eq_left (by linarith : 2 ≤ X i),max_eq_right h]
  · intro i hi
    simp only [field,ite_eq_right hi.2.ne,ite_eq_right (by norm_num : (0:ℝ) ≠ 2),z]
    ring
  · norm_num [field,z]; ring
  have eq : (∫ z in (0:ℝ)..2, field X z) = ∫ z in (0:ℝ)..2, rank X z-1 := by
    rw [intervalIntegral.integral_of_le h,intervalIntegral.integral_of_le h,
      ← integral_Ico_eq_integral_Ioc,← integral_Ico_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Ico fun i hi => ite_eq_right hi.2.ne
  have symm : (fun i => clip X (2-i)) = fun i => 2-clip X i := by
    funext i
    simp only [clip,f.mirror]
    rcases le_total (X i) 0 with a | a
    · rw [min_eq_left (by linarith : 2 ≤ 2-X i),max_eq_right h,
        min_eq_right (a.trans h),max_eq_left a,sub_zero]
    rcases le_total (X i) 2 with b | b
    · rw [min_eq_right (by linarith : 2-X i ≤ 2),max_eq_right (sub_nonneg.mpr b),
        min_eq_right b,max_eq_right a]
    rw [min_eq_right (by linarith : 2-X i ≤ 2),max_eq_left (sub_nonpos.mpr b),
      min_eq_left b,max_eq_right h,sub_self]
  have m := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2) (clip X) 2
  rw [symm,intervalIntegral.integral_sub intervalIntegrable_const
    (c.intervalIntegrable _ _),intervalIntegral.integral_const,smul_eq_mul,sub_self,sub_zero] at m
  rw [eq,intervalIntegral.integral_sub r.mono.intervalIntegrable intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,r.area h c.measurable inside]
  linarith

end TwoStream.Charge.Mirror
