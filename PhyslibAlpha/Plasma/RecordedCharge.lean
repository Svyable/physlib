/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.PairedEscape
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recorded positions between absorbing electrodes
The largest position error is already present on a shared live label when one exists.

## i. Overview

Both records are monotone. Outside their shared live interval, one is pinned
to the nearer electrode. Continuity supplies the right trace at the last label.

## ii. Key results

* `Escape.recorded` extends an error estimate across both absorbed tails.
* `Escape.recorded_offset` controls voltage feedback without a loss budget.

## iii. Table of contents

- A. Electrode traces
- B. Record comparison
- C. Voltage feedback

## iv. References

The recorded first moment identity is proved in EscapeMoment.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Charge
open Set MeasureTheory

/-! ## A. Electrode traces -/

variable {M d U L B l h R i : ℝ} {F X H G Y E : ℝ → ℝ}
    (o : Escape M d U L B F X H) (g : Escape M d U l h G Y E)
    (cx : ContinuousOn X (Icc 0 M)) (cy : ContinuousOn Y (Icc 0 M))

include o

lemma Escape.left_pin (hl : 0 < L) : X L = 0 :=
  le_antisymm ((o.rank.cut _ hl (o.live.trans o.cap) 0).mpr o.left.ge)
    (o.inside ⟨hl.le,o.live.trans o.cap⟩).1

include cx in
lemma Escape.right_pin (hb : B < M) : X B = d := by
  have a := o.nonneg.trans o.live
  have e := o.right M ⟨hb,le_rfl⟩
  apply le_antisymm (o.inside ⟨a,o.cap⟩).2
  by_contra! lt
  obtain ⟨z,z₁,z₂⟩ := exists_between lt
  obtain ⟨j,hj,eq⟩ := intermediate_value_Icc o.cap (cx.mono (Icc_subset_Icc a le_rfl))
    (show z ∈ Icc (X B) (X M) from ⟨z₁.le,z₂.le.trans_eq e.symm⟩)
  rcases hj.1.eq_or_lt with rfl | lt'
  · exact z₁.ne eq
  · exact z₂.ne (eq.symm.trans (o.right j ⟨lt',hj.2⟩))

include cx in
lemma Escape.record_order (ord : StrictMonoOn X (Icc L B)) : MonotoneOn X (Icc 0 M) := by
  intro i hi j hj ij
  rcases lt_or_ge i L with a | a
  · have hl := hi.1.trans_lt a
    rcases hi.1.eq_or_lt with rfl | pos
    · have z : X 0 ≤ 0 := by
        by_contra! e
        obtain ⟨z,z₁,z₂⟩ := exists_between e
        obtain ⟨k,hk,eq⟩ := intermediate_value_Icc' hl.le
          (cx.mono (Icc_subset_Icc le_rfl (o.live.trans o.cap)))
          (show z ∈ Icc (X L) (X 0) from ⟨(o.left_pin hl).le.trans z₁.le,z₂.le⟩)
        rcases hk.1.eq_or_lt with e' | pos
        · rw [← e'] at eq
          exact z₂.ne' eq
        · exact z₁.not_ge (eq.ge.trans ((o.rank.cut _ pos
            (hk.2.trans (o.live.trans o.cap)) 0).mpr (hk.2.trans_eq o.left.symm)))
      exact z.trans (o.inside hj).1
    exact ((o.rank.cut _ pos hi.2 0).mpr (a.le.trans_eq o.left.symm)).trans (o.inside hj).1
  rcases lt_or_ge B j with b | b
  · exact (o.inside hi).2.trans_eq (o.right j ⟨b,hj.2⟩).symm
  exact ord.monotoneOn ⟨a,ij.trans b⟩ ⟨a.trans ij,b⟩ ij

/-! ## B. Record comparison -/

include g cx cy

/-- On each outer strip the error is largest at the shared endpoint. -/
lemma Escape.recorded (ox : StrictMonoOn X (Icc L B)) (oy : StrictMonoOn Y (Icc l h))
    (ol : max L l ≤ min B h)
    (move : ∀ j ∈ Icc (max L l) (min B h), |X j - Y j| ≤ R)
    (hi : i ∈ Icc 0 M) : |X i - Y i| ≤ R := by
  have a := o.nonneg.trans (le_max_left L l)
  have b := (min_le_left B h).trans o.cap
  have mx := o.record_order cx ox
  have my := g.record_order cy oy
  rcases lt_or_ge i (max L l) with left | left
  · have e := abs_le.mp (move _ (left_mem_Icc.mpr ol))
    have j : max L l ∈ Icc 0 M := ⟨a,ol.trans b⟩
    have ex := mx hi j left.le
    have ey := my hi j left.le
    have pin : X (max L l) = 0 ∨ Y (max L l) = 0 := by
      rcases max_choice L l with z | z
      · left; rw [z]; exact o.left_pin (hi.1.trans_lt (left.trans_eq z))
      · right; rw [z]; exact g.left_pin (hi.1.trans_lt (left.trans_eq z))
    rcases pin with z | z <;> exact abs_le.mpr
      ⟨by linarith [(o.inside hi).1],by linarith [(g.inside hi).1]⟩
  rcases lt_or_ge (min B h) i with right | right
  · have e := abs_le.mp (move _ (right_mem_Icc.mpr ol))
    have j : min B h ∈ Icc 0 M := ⟨a.trans ol,b⟩
    have ex := mx j hi right.le
    have ey := my j hi right.le
    have pin : X (min B h) = d ∨ Y (min B h) = d := by
      rcases min_choice B h with z | z
      · left; rw [z]; exact o.right_pin cx (z.ge.trans_lt right |>.trans_le hi.2)
      · right; rw [z]; exact g.right_pin cy (z.ge.trans_lt right |>.trans_le hi.2)
    rcases pin with z | z <;> exact abs_le.mpr
      ⟨by linarith [(g.inside hi).2],by linarith [(o.inside hi).2]⟩
  exact move i ⟨left,right⟩

/-! ## C. Voltage feedback -/

lemma Escape.recorded_offset (hd : 0 < d) (move : ∀ j ∈ Icc 0 M, |X j - Y j| ≤ R) :
    |(H 0-L) - (E 0-l)| ≤ M/d*R := by
  have hm := o.nonneg.trans (o.live.trans o.cap)
  have ix := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hm cx
  have iy := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hm cy
  rw [o.offset hd,g.offset hd,add_sub_add_left_eq_sub,← sub_div,
    ← intervalIntegral.integral_sub ix iy,abs_div,abs_of_pos hd,div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hd.le
  refine (intervalIntegral.abs_integral_le_integral_abs hm).trans ?_
  simpa only [sub_zero] using Kinetic.integralBound hm (ix.sub iy) move

end TwoStream.Charge
