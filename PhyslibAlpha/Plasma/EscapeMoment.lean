/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.SheetTurning
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Charge and first moments after electrode escape
Retain the original labels and record escaped positions at their exit electrode.

## i. Overview

The left loss is L and the right loss is M - B. The recorded cumulative
charge F includes the left loss. On the half-open gap the physical cumulative
charge is F - L. The physical right trace excludes the recorded right loss.
The first moment of charge still in the gap integrates positions from L to B.
The recorded moment adds exactly d times the right loss.

## ii. Key results

* `Escape.moment` separates surviving and escaped first moments.
* `Escape.electrodes` identifies the two signed field errors.
* `Escape.offset_bound` uses displacement on a retained label interval only.

## iii. Table of contents

- A. Recorded labels
- B. Electrode fields
- C. Moment comparison

## iv. References

The area argument uses Ranked.area from SheetGauss.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Charge
open Set MeasureTheory

/-! ## A. Recorded labels -/

/-- Ordered charge at an observation time. Labels beyond B have reached d.
The field H counts only surviving charge. The signed voltage is U. -/
structure Escape (M d U L B : ℝ) (F X H : ℝ → ℝ) : Prop where
  rank : Ranked M F X
  measurable : Measurable X
  inside : MapsTo X (Icc 0 M) (Icc 0 d)
  left : F 0 = L
  live : L ≤ B
  cap : B ≤ M
  right : ∀ i ∈ Ioc B M, X i = d
  gauss : ∀ z ∈ Ico 0 d, H z = H 0 - L + F z
  trace : H d = H 0 - L + B
  voltage : (∫ z in (0:ℝ)..d, H z) = U

variable {M d U L B l h R : ℝ} {F X H G Y E : ℝ → ℝ}

lemma Escape.nonneg (o : Escape M d U L B F X H) : 0 ≤ L :=
  o.left ▸ (o.rank.bounds 0).1

lemma Escape.surviving (o : Escape M d U L B F X H) {z : ℝ} (hz : z ∈ Ico 0 d) :
    F z ∈ Icc L B := by
  refine ⟨o.left ▸ o.rank.mono hz.1, ?_⟩
  by_contra! e
  have hm := (o.rank.bounds z).2
  have r := (o.rank.cut _ ((o.nonneg.trans o.live).trans_lt e) hm z).mpr le_rfl
  rw [o.right _ ⟨e,hm⟩] at r
  exact hz.2.not_ge r

private lemma boundedIntegral {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ M) (ab : a ≤ b)
    (mx : Measurable X) (inside : MapsTo X (Icc 0 M) (Icc 0 d)) :
    IntervalIntegrable X volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ab]
  refine (integrableOn_const (C := d) (s := Icc a b) (μ := volume) (by finiteness)).mono'
    mx.aestronglyMeasurable.restrict (ae_restrict_of_forall_mem measurableSet_Icc ?_)
  intro i hi
  have e := inside (Icc_subset_Icc ha hb hi)
  rw [Real.norm_eq_abs, abs_of_nonneg e.1]
  exact e.2

/-- Only right exits contribute to the recorded first moment. -/
lemma Escape.moment (o : Escape M d U L B F X H) :
    (∫ i in (0:ℝ)..M, X i) = (∫ i in L..B, X i) + (M-B)*d := by
  have hl := o.nonneg
  have lm := o.live.trans o.cap
  have hb := hl.trans o.live
  have ix := boundedIntegral hl o.cap o.live o.measurable o.inside
  have iz := boundedIntegral le_rfl lm hl o.measurable o.inside
  have iy := boundedIntegral hb le_rfl o.cap o.measurable o.inside
  have z : (∫ i in (0:ℝ)..L, X i) = ∫ _ in (0:ℝ)..L, (0:ℝ) := by
    rw [intervalIntegral.integral_of_le hl, intervalIntegral.integral_of_le hl]
    refine setIntegral_congr_fun measurableSet_Ioc fun i hi => ?_
    have im := hi.2.trans lm
    exact le_antisymm ((o.rank.cut i hi.1 im 0).mpr (o.left.symm ▸ hi.2))
      (o.inside ⟨hi.1.le,im⟩).1
  have e : (∫ i in B..M, X i) = ∫ _ in B..M, d := by
    rw [intervalIntegral.integral_of_le o.cap, intervalIntegral.integral_of_le o.cap]
    exact setIntegral_congr_fun measurableSet_Ioc fun i hi => o.right i hi
  rw [← intervalIntegral.integral_add_adjacent_intervals (iz.trans ix) iy,
    ← intervalIntegral.integral_add_adjacent_intervals iz ix, z, e]
  simp [intervalIntegral.integral_const]

/-! ## B. Electrode fields -/

/-- Subtracting left exits recovers the offset in the original charge coordinates. -/
lemma Escape.offset (o : Escape M d U L B F X H) (hd : 0 < d) :
    H 0 - L = U/d - M + (∫ i in (0:ℝ)..M, X i) / d := by
  have e : (∫ z in (0:ℝ)..d, H z) = ∫ z in (0:ℝ)..d, H 0 - L + F z := by
    rw [intervalIntegral.integral_of_le hd.le, intervalIntegral.integral_of_le hd.le,
      ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Ico fun z hz => o.gauss z hz
  rw [o.voltage, intervalIntegral.integral_add intervalIntegrable_const
    o.rank.mono.intervalIntegrable, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    o.rank.area hd.le o.measurable o.inside] at e
  field_simp
  linarith

/-- Signed electrode discrepancies separate the effects of charge and moment loss. -/
lemma Escape.electrodes (o : Escape M d U L B F X H) (g : GaussData M d U G Y E)
    (hd : 0 < d) :
    let Δ := ((∫ i in L..B, X i) - ∫ i in (0:ℝ)..M, Y i) / d
    H 0 - E 0 = Δ + (L + (M-B)) ∧ H d - E d = Δ := by
  have e := o.offset hd
  rw [o.moment] at e
  dsimp only
  rw [o.trace, g.gauss _ (right_mem_Icc.mpr hd.le), g.full, g.offset hd]
  field_simp at e ⊢
  constructor <;> linarith

/-! ## C. Moment comparison -/

private lemma piece {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ M) (ab : a ≤ b)
    (mx : Measurable X) (ix : MapsTo X (Icc 0 M) (Icc 0 d))
    (my : Measurable Y) (iy : MapsTo Y (Icc 0 M) (Icc 0 d))
    (move : ∀ i ∈ Icc a b, |X i - Y i| ≤ R) :
    |∫ i in a..b, X i - Y i| ≤ (b-a)*R :=
  (intervalIntegral.abs_integral_le_integral_abs ab).trans (Kinetic.integralBound ab
    ((boundedIntegral ha hb ab mx ix).sub (boundedIntegral ha hb ab my iy)) move)

/-- Any retained label interval suffices. The omitted charge is priced at the gap length. -/
lemma Escape.moment_bound (o : Escape M d U L B F X H) (g : GaussData M d U G Y E)
    (hl : 0 ≤ l) (lh : l ≤ h) (hm : h ≤ M)
    (move : ∀ i ∈ Icc l h, |X i - Y i| ≤ R) :
    |(∫ i in (0:ℝ)..M, X i) - ∫ i in (0:ℝ)..M, Y i| ≤ (h-l)*R + (l+(M-h))*d := by
  have m := hl.trans (lh.trans hm)
  have b (i : ℝ) (hi : i ∈ Icc 0 M) : |X i - Y i| ≤ d := by
    obtain ⟨a,c⟩ := o.inside hi
    obtain ⟨e,f⟩ := g.inside hi
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have u := piece le_rfl (lh.trans hm) hl o.measurable o.inside g.measurable g.inside
    (fun i hi => b i (Icc_subset_Icc le_rfl (lh.trans hm) hi))
  have v := piece hl hm lh o.measurable o.inside g.measurable g.inside move
  have w := piece (hl.trans lh) le_rfl hm o.measurable o.inside g.measurable g.inside
    (fun i hi => b i (Icc_subset_Icc (hl.trans lh) le_rfl hi))
  have ix := boundedIntegral le_rfl le_rfl m o.measurable o.inside
  have iy := boundedIntegral le_rfl le_rfl m g.measurable g.inside
  have sub {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ M) (ab : a ≤ b) :
      IntervalIntegrable (fun i => X i - Y i) volume a b :=
    (boundedIntegral ha hb ab o.measurable o.inside).sub
      (boundedIntegral ha hb ab g.measurable g.inside)
  rw [← intervalIntegral.integral_sub ix iy,
    ← intervalIntegral.integral_add_adjacent_intervals (sub le_rfl hm (hl.trans lh))
      (sub (hl.trans lh) le_rfl hm),
    ← intervalIntegral.integral_add_adjacent_intervals (sub le_rfl (lh.trans hm) hl)
      (sub hl hm lh)]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add u v)) w).trans ?_)
  exact le_of_eq (by ring)

lemma Escape.offset_bound (o : Escape M d U L B F X H) (g : GaussData M d U G Y E)
    (hd : 0 < d) (hl : 0 ≤ l) (lh : l ≤ h) (hm : h ≤ M)
    (move : ∀ i ∈ Icc l h, |X i - Y i| ≤ R) :
    |H 0 - L - E 0| ≤ (h-l)/d*R + (l+(M-h)) := by
  rw [o.offset hd, g.offset hd, add_sub_add_left_eq_sub, ← sub_div, abs_div, abs_of_pos hd,
    div_le_iff₀ hd]
  exact (o.moment_bound g hl lh hm move).trans_eq (by field_simp)

end TwoStream.Charge
