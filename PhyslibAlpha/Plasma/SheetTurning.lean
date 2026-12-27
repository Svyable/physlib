/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.SheetGauss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear stability of singular turning points
Position transport moves a zero by at most the transport radius plus a cubic correction.

## i. Overview

Shift the observation point towards the reference join by the transport radius.
If the shift has not reached the join, rank comparison bounds the reference
field there by the electrode offset error. Only this residual field needs
the cubic inverse. The estimate needs no spatial density bound or assumed
concentration modulus. It applies to a cold reference at observation time,
while both ordered populations obey the confined fixed voltage equations.

## ii. Key results

* `GaussData.shifted` separates spatial displacement from electrode error.
* `PlanarFlow.cubic` bounds the residual by the cube of the propagated radius.
* `PlanarFlow.linear` gives a uniform linear bound in the initial errors.

## iii. Table of contents

- A. Rank comparison near the join
- B. Interior zeros
- C. Initial data

## iv. References

SheetGauss gives the force law. CubicTransport gives the cold reference inverse.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Charge
open Set VirtualCathode

/-! ## A. Rank comparison near the join -/

variable {M d U R ε k w : ℝ} {F G X Y H E x a y b : ℝ → ℝ} {s : Shape}

lemma GaussData.field_mono (h : GaussData M d U G Y E) : MonotoneOn E (Icc 0 d) := by
  intro u hu v hv l
  rw [h.gauss u hu, h.gauss v hv]
  exact add_le_add_right (h.rank.mono l) _

lemma Reference.at_join (h : Reference s k d x a y b E) : E (x s.l) = 0 := by
  have e := h.left 0 (left_mem_Icc.mpr s.hl.le)
  simpa [h.join.left.origin, h.join.traces.1] using e

/-- The shift only needs rank comparisons in the direction of the reference zero.
The observation field need not have a unique zero. -/
lemma GaussData.shifted (obs : GaussData M d U F X H) (base : GaussData M d U G Y E)
    (ref : Reference s k d x a y b E) (hr : 0 ≤ R)
    (move : ∀ i ∈ Icc 0 M, |X i - Y i| ≤ R) (off : |H 0 - E 0| ≤ ε)
    (hw : w ∈ Icc 0 d) (zero : H w = 0) :
    6*k^4*(|w - x s.l| - R) ≤ ε^3 := by
  have hj : x s.l ∈ Icc 0 d := ⟨ref.join.location.2.2.1.le,ref.join.location.2.2.2.le⟩
  have z := obs.gauss w hw
  rw [zero] at z
  have he := (abs_nonneg _).trans off
  by_cases near : |w - x s.l| ≤ R
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr near)).trans
      (by positivity)
  rcases le_total w (x s.l) with l | l
  · rw [abs_of_nonpos (sub_nonpos.mpr l)] at near ⊢
    have hu : w + R ∈ Icc 0 d := ⟨add_nonneg hw.1 hr, by linarith [hj.2]⟩
    have sign := base.field_mono hu hj (by linarith)
    rw [ref.at_join] at sign
    have cut := (base.rank.shift_iff (r := R) obs.rank).mp
      (fun i hi hm => by linarith [(abs_le.mp (move i ⟨hi.le,hm⟩)).1]) w
    have small : |E (w + R)| ≤ ε := by
      rw [abs_of_nonpos sign, base.gauss _ hu]
      linarith [(abs_le.mp off).2]
    rw [show -(w - x s.l) - R = |w + R - x s.l| by
      rw [abs_of_nonpos (by linarith : w + R - x s.l ≤ 0)]; ring]
    exact (inverse ref hu).trans (pow_le_pow_left₀ (abs_nonneg _) small 3)
  · rw [abs_of_nonneg (sub_nonneg.mpr l)] at near ⊢
    have hu : w - R ∈ Icc 0 d := ⟨by linarith [hj.1], by linarith [hw.2]⟩
    have sign := base.field_mono hj hu (by linarith)
    rw [ref.at_join] at sign
    have cut := (obs.rank.shift_iff (r := R) base.rank).mp
      (fun i hi hm => by linarith [(abs_le.mp (move i ⟨hi.le,hm⟩)).2]) (w - R)
    rw [sub_add_cancel] at cut
    have small : |E (w - R)| ≤ ε := by
      rw [abs_of_nonneg sign, base.gauss _ hu]
      linarith [(abs_le.mp off).1]
    rw [show w - x s.l - R = |w - R - x s.l| by
      rw [abs_of_nonneg (by linarith : 0 ≤ w - R - x s.l)]; ring]
    exact (inverse ref hu).trans (pow_le_pow_left₀ (abs_nonneg _) small 3)

/-! ## B. Interior zeros -/

lemma GaussData.full (obs : GaussData M d U F X H) : F d = M := by
  have hm := (obs.rank.bounds d).1.trans (obs.rank.bounds d).2
  apply le_antisymm (obs.rank.bounds d).2
  rcases hm.eq_or_lt with h | h
  · exact h ▸ (obs.rank.bounds d).1
  exact (obs.rank.cut _ h le_rfl d).mp (obs.inside (right_mem_Icc.mpr hm)).2

/-- Equal total charge makes the electrode errors identical. Strict endpoint
margins in the reference thus suffice for an interior zero. -/
lemma GaussData.interior (obs : GaussData M d U F X H) (base : GaussData M d U G Y E)
    (hd : 0 < d) (off : |H 0 - E 0| ≤ ε) (ch : ContinuousOn H (Icc 0 d))
    (lo : E 0 < -ε) (hi : ε < E d) : ∃ w ∈ Ioo 0 d, H w = 0 := by
  have neg : H 0 < 0 := by linarith [(abs_le.mp off).2]
  have pos : 0 < H d := by
    rw [base.gauss d (right_mem_Icc.mpr hd.le), base.full] at hi
    rw [obs.gauss d (right_mem_Icc.mpr hd.le), obs.full]
    linarith [(abs_le.mp off).1]
  obtain ⟨u,hu,e⟩ := intermediate_value_Icc hd.le ch
    (show (0:ℝ) ∈ Icc (H 0) (H d) from ⟨neg.le,pos.le⟩)
  exact ⟨u,⟨hu.1.lt_of_ne (fun v => neg.ne (v ▸ e)),
    hu.2.lt_of_ne (fun v => pos.ne' (v ▸ e))⟩,e⟩

/-! ## C. Initial data -/

variable {T t p v r : ℝ} {u : ℝ → ℝ} {A B P Q V W J K : ℝ → ℝ → ℝ}
    (f : PlanarFlow M d T u A P V J) (g : PlanarFlow M d T u B Q W K)
    (hd : 0 < d) (hm : 0 ≤ M) (hr : 0 < r) (freq : r^2 = M/d)
    (pos : ∀ i ∈ Icc 0 M, |P 0 i - Q 0 i| ≤ p)
    (vel : ∀ i ∈ Icc 0 M, |V 0 i - W 0 i| ≤ v)
    (ht : t ∈ Icc 0 T)

include f g hd hm hr freq pos vel ht

/-- Electrode error grows at most as the position envelope times the mean density. -/
lemma PlanarFlow.electrode : |J t 0 - K t 0| ≤ M/d * radius r p v t :=
  f.offset_bound g hd hm ht
    (fun _ hi => (f.sheet hd).stability (g.sheet hd) hd hm hr freq pos vel ht hi)

/-- At common voltage the error beyond the transport radius is at most cubic. -/
lemma PlanarFlow.cubic (ref : Reference s k d x a y b (K t))
    (hw : w ∈ Icc 0 d) (zero : J t w = 0) :
    6*k^4*(|w - x s.l| - radius r p v t) ≤ (M/d * radius r p v t)^3 := by
  have move (i : ℝ) (hi : i ∈ Icc 0 M) :=
    (f.sheet hd).stability (g.sheet hd) hd hm hr freq pos vel ht hi
  have nonneg := (abs_nonneg _).trans (move 0 (left_mem_Icc.mpr hm))
  exact (f.data t ht).shifted (g.data t ht) ref nonneg move
    (f.electrode g hd hm hr freq pos vel ht) hw zero

/-- Linear stability for every initial error size. Beyond the gap length
the geometric bound suffices. No smallness hypothesis is needed. -/
lemma PlanarFlow.linear (ref : Reference s k d x a y b (K t))
    (hw : w ∈ Icc 0 d) (zero : J t w = 0) :
    |w - x s.l| ≤ (1 + (M/d)^3*d^2/(6*k^4)) * radius r p v t := by
  have hk := ref.join.right.amplitude
  have nonneg := (abs_nonneg _).trans ((f.sheet hd).stability (g.sheet hd)
    hd hm hr freq pos vel ht (left_mem_Icc.mpr hm))
  rw [add_mul, one_mul, ← sub_le_iff_le_add', div_mul_eq_mul_div,
    le_div_iff₀ (by positivity : 0 < 6*k^4)]
  rcases le_total (radius r p v t) d with l | l
  · have h := f.cubic g hd hm hr freq pos vel ht ref hw zero
    rw [mul_pow] at h
    have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nonneg l 2)
      (show 0 ≤ (M/d)^3 * radius r p v t by positivity)
    linarith
  · have e : |w - x s.l| ≤ d := by
      obtain ⟨_,_,lo,hi⟩ := ref.join.location
      exact abs_le.mpr ⟨by linarith [hw.1], by linarith [hw.2]⟩
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (e.trans l))
      (by positivity)).trans (by positivity)

/-- With electrode margins larger than the propagated offset, an interior
zero exists and obeys the residual estimate. -/
lemma PlanarFlow.interior_turn (ref : Reference s k d x a y b (K t))
    (ch : ContinuousOn (J t) (Icc 0 d)) (lo : K t 0 < -(M/d * radius r p v t))
    (hi : M/d * radius r p v t < K t d) :
    ∃ z ∈ Ioo 0 d, J t z = 0 ∧
      6*k^4*(|z - x s.l| - radius r p v t) ≤ (M/d * radius r p v t)^3 := by
  obtain ⟨z,hz,e⟩ := (f.data t ht).interior (g.data t ht) hd
    (f.electrode g hd hm hr freq pos vel ht) ch lo hi
  exact ⟨z,hz,e,f.cubic g hd hm hr freq pos vel ht ref (Ioo_subset_Icc_self hz) e⟩

end TwoStream.Charge
