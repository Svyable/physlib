/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.ExitWindows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cancellation of shared electrode losses
Only unmatched exits and displacement of shared live labels affect the force difference.

## i. Overview

The same initial charge labels are used for two absorbing populations.
At a fixed time each live interval has its own endpoints. The integrals
outside their union cancel exactly. On their intersection we pay the
position error, and on the two unmatched strips we pay the gap length.

## ii. Key results

* `Escape.paired_moment` bounds the difference of recorded moments.
* `Escape.paired_offset` compares forces at equal surviving labels.

## iii. Table of contents

- A. Cancellation
- B. Moment comparison
- C. Common voltage

## iv. References

EscapeMoment gives the original-label convention for absorbed charge.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Charge
open Set MeasureTheory

/-! ## A. Cancellation -/

variable {M d U L B l h R : ℝ} {F X H G Y E : ℝ → ℝ}

private lemma trim (o : Escape M d U L B F X H) (cx : ContinuousOn X (Icc 0 M))
    {a b : ℝ} (ha : 0 ≤ a) (al : a ≤ L) (bb : B ≤ b) (bm : b ≤ M) :
    (∫ i in (0:ℝ)..M, X i) = (∫ i in a..b, X i) + (M-b)*d := by
  have ab := al.trans (o.live.trans bb)
  have ix {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ M) (e : u ≤ v) :
      IntervalIntegrable X volume u v :=
    ContinuousOn.intervalIntegrable_of_Icc e (cx.mono (Icc_subset_Icc hu hv))
  have left : (∫ i in (0:ℝ)..a, X i) = ∫ _ in (0:ℝ)..a, (0:ℝ) := by
    rw [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le ha]
    refine setIntegral_congr_fun measurableSet_Ioc fun i hi => ?_
    have im := hi.2.trans (ab.trans bm)
    exact le_antisymm ((o.rank.cut _ hi.1 im 0).mpr ((hi.2.trans al).trans_eq o.left.symm))
      (o.inside ⟨hi.1.le,im⟩).1
  have right : (∫ i in b..M, X i) = ∫ _ in b..M, d := by
    rw [intervalIntegral.integral_of_le bm, intervalIntegral.integral_of_le bm]
    exact setIntegral_congr_fun measurableSet_Ioc fun i hi => o.right i ⟨bb.trans_lt hi.1,hi.2⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (ix le_rfl bm (ha.trans ab))
      (ix (ha.trans ab) le_rfl bm),
    ← intervalIntegral.integral_add_adjacent_intervals (ix le_rfl (ab.trans bm) ha)
      (ix ha bm ab), left, right]
  simp [intervalIntegral.integral_const]

/-! ## B. Moment comparison -/

private lemma strips (cx : ContinuousOn X (Icc 0 M)) (cy : ContinuousOn Y (Icc 0 M))
    {a b c e : ℝ} (ha : 0 ≤ a) (ab : a ≤ b) (bc : b ≤ c) (ce : c ≤ e) (em : e ≤ M)
    (span : ∀ i ∈ Icc 0 M, |X i - Y i| ≤ d)
    (move : ∀ i ∈ Icc b c, |X i - Y i| ≤ R) :
    |(∫ i in a..e, X i) - ∫ i in a..e, Y i| ≤ (c-b)*R + (b-a+(e-c))*d := by
  have sub : Icc a e ⊆ Icc 0 M := Icc_subset_Icc ha em
  have ae := ab.trans (bc.trans ce)
  have ix := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) ae (cx.mono sub)
  have iy := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) ae (cy.mono sub)
  have int {u v : ℝ} (hu : a ≤ u) (hv : v ≤ e) (uv : u ≤ v) :
      IntervalIntegrable (fun i => X i - Y i) volume u v :=
    ContinuousOn.intervalIntegrable_of_Icc uv
      ((cx.sub cy).mono ((Icc_subset_Icc hu hv).trans sub))
  have ia := int le_rfl (bc.trans ce) ab
  have ib := int ab ce bc
  have ic := int (ab.trans bc) le_rfl ce
  have A := (intervalIntegral.abs_integral_le_integral_abs ab).trans
    (Kinetic.integralBound ab ia (fun i hi => span i (sub ⟨hi.1,hi.2.trans (bc.trans ce)⟩)))
  have B' := (intervalIntegral.abs_integral_le_integral_abs bc).trans
    (Kinetic.integralBound bc ib move)
  have C := (intervalIntegral.abs_integral_le_integral_abs ce).trans
    (Kinetic.integralBound ce ic (fun i hi => span i (sub ⟨(ab.trans bc).trans hi.1,hi.2⟩)))
  rw [← intervalIntegral.integral_sub ix iy,
    ← intervalIntegral.integral_add_adjacent_intervals (ia.trans ib) ic,
    ← intervalIntegral.integral_add_adjacent_intervals ia ib]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add A B')) C).trans_eq (by ring))

/-- The common exited tails contribute zero, even if almost all charge has escaped. -/
lemma Escape.paired_moment (o : Escape M d U L B F X H) (g : Escape M d U l h G Y E)
    (cx : ContinuousOn X (Icc 0 M)) (cy : ContinuousOn Y (Icc 0 M))
    (overlap : max L l ≤ min B h)
    (move : ∀ i ∈ Icc (max L l) (min B h), |X i - Y i| ≤ R) :
    |(∫ i in (0:ℝ)..M, X i) - ∫ i in (0:ℝ)..M, Y i| ≤
      (min B h - max L l)*R + (|L-l| + |B-h|)*d := by
  have a := le_min o.nonneg g.nonneg
  have b := max_le o.cap g.cap
  rw [trim o cx a (min_le_left _ _) (le_max_left _ _) b,
    trim g cy a (min_le_right _ _) (le_max_right _ _) b, add_sub_add_right_eq_sub]
  have w (u v : ℝ) : |u-v| = max u v - min u v := by
    rcases le_total u v with e | e
    · rw [max_eq_right e,min_eq_left e,abs_of_nonpos (sub_nonpos.mpr e)]; ring
    · rw [max_eq_left e,min_eq_right e,abs_of_nonneg (sub_nonneg.mpr e)]
  rw [w L l,w B h]
  refine strips cx cy a (min_le_max) overlap (min_le_max) b ?_ move
  intro i hi
  obtain ⟨p,q⟩ := o.inside hi
  obtain ⟨r,s⟩ := g.inside hi
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-! ## C. Common voltage -/

/-- At common voltage the total force cost is bounded by mean charge density
times displacement plus the sum of absolute discrepancies in the two losses. -/
lemma Escape.paired_offset (o : Escape M d U L B F X H) (g : Escape M d U l h G Y E)
    (hd : 0 < d) (cx : ContinuousOn X (Icc 0 M)) (cy : ContinuousOn Y (Icc 0 M))
    (overlap : max L l ≤ min B h)
    (move : ∀ i ∈ Icc (max L l) (min B h), |X i - Y i| ≤ R) :
    |(H 0-L) - (E 0-l)| ≤ M/d*R + (|L-l| + |B-h|) := by
  have nonneg := (abs_nonneg _).trans (move _ (left_mem_Icc.mpr overlap))
  have len : min B h - max L l ≤ M := by
    linarith [min_le_left B h,le_max_left L l,o.cap,o.nonneg]
  rw [o.offset hd,g.offset hd,add_sub_add_left_eq_sub,← sub_div,abs_div,abs_of_pos hd,
    div_le_iff₀ hd]
  refine (o.paired_moment g cx cy overlap move).trans ?_
  rw [add_mul (M/d*R),div_mul_eq_mul_div,div_mul_cancel₀ _ hd.ne']
  exact add_le_add_left (mul_le_mul_of_nonneg_right len nonneg) _

end TwoStream.Charge
