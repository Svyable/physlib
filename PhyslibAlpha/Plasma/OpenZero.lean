/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.OpenEntry
public import PhyslibAlpha.Plasma.VoltagePersistence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Open boundary stability of a singular zero

## i. Overview

At observation time the two active intervals agree. Their endpoints
may move during the comparison. Sample the reference field one error
radius from each boundary to certify the signs of the perturbed field.

## ii. Key results

* `openTracking` gives a linear error with cubic correction.
* `openPersist` proves existence and uniqueness under an electrode margin.

## iii. Table of contents

- A. Moving charge interval
- B. Interior persistence

## iv. References

VoltagePersistence gives the fixed interval test.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Rank
open Set Real VirtualCathode

/-! ## A. Moving charge interval -/

variable {d T t c p v M : ℝ} {L U r s : ℝ → ℝ} {X Y V W E H : ℝ → ℝ → ℝ}

variable (f : OpenFlow L U d T r X V E) (g : OpenFlow L U d T s Y W H)
    (hd : 0 < d) (drive : sameDrive d T E H) (rate : ∀ u ∈ Icc 0 T, 2*(U u-L u)/d ≤ c^2)
    (data : Traces L U d T p v X V Y W)

include f g hd drive rate data


lemma openForce (ht : t ∈ Icc 0 T) (hc : 0 ≤ c) :
    |2*(r t-s t)| ≤ c^2*((p+t*v)*exp (c*t)) := by
  obtain ⟨i,hi,_⟩ := (f.cover t ht).full 0 (left_mem_Icc.mpr hd.le)
  have m {j : ℝ} (hj : j ∈ Icc (L t) (U t)) := propagate f g hd drive rate data ht hc hj
  have z := acceleration hd ((abs_nonneg _).trans (m hi))
    (f.cover t ht) (g.cover t ht) (drive t ht) (fun _ hj => m hj) hi
  rw [(f.cover t ht).law i hi,(g.cover t ht).law i hi,abs_sub_comm,
    show 2*(i-s t)-2*(i-r t) = 2*(r t-s t) by ring] at z
  exact z.trans (mul_le_mul_of_nonneg_right (rate t ht) ((abs_nonneg _).trans (m hi)))

variable {σ : Shape} {k w : ℝ} {x a y B : ℝ → ℝ}

/-- Displacement at any existing zero, including a boundary zero. -/
lemma openTracking (ht : t ∈ Icc 0 T) (hc : 0 ≤ c)
    (ref : Charge.Reference σ k d x a y B (E t))
    (hw : w ∈ Icc 0 d) (zero : H t w = 0) :
    6*k^4*(|w-x σ.l| - (p+t*v)*exp (c*t)) ≤ (c^2*((p+t*v)*exp (c*t)))^3 := by
  obtain ⟨i,hi,e⟩ := (g.cover t ht).full w hw
  have m := propagate f g hd drive rate data ht hc hi
  rw [e] at m
  have z := (g.cover t ht).law i hi
  rw [e,zero] at z
  have a₁ := openForce f g hd drive rate data ht hc
  have eq : E t (X i t) = -(2*(r t-s t)) := by
    rw [(f.cover t ht).law i hi]
    linarith
  have b := Charge.inverse ref (f.inside t ht i hi)
  rw [eq,abs_neg] at b
  refine le_trans ?_ (b.trans (pow_le_pow_left₀ (abs_nonneg _) a₁ 3))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [abs_sub_comm] at m
  linarith [abs_sub_le w (X i t) (x σ.l)]

/-- Global linear bound. For radius above one use the diameter of the gap. -/
lemma openLinear (ht : t ∈ Icc 0 T) (hc : 0 ≤ c)
    (ref : Charge.Reference σ k d x a y B (E t))
    (hw : w ∈ Icc 0 d) (zero : H t w = 0) :
    |w-x σ.l| ≤ max d (1+c^6/(6*k^4)) * ((p+t*v)*exp (c*t)) := by
  let R := (p+t*v)*exp (c*t)
  have hk := ref.join.right.amplitude
  have hj : x σ.l ∈ Icc 0 d :=
    ⟨ref.join.location.2.2.1.le,ref.join.location.2.2.2.le⟩
  obtain ⟨i,hi,_⟩ := (g.cover t ht).full w hw
  have pos : 0 ≤ R := (abs_nonneg _).trans (propagate f g hd drive rate data ht hc hi)
  rcases le_total 1 R with l | l
  · have z : |w-x σ.l| ≤ d := abs_le.mpr
      ⟨by linarith [hw.1,hj.2],by linarith [hw.2,hj.1]⟩
    exact z.trans ((le_mul_of_one_le_right hd.le l).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) pos))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) pos)
  have z := openTracking f g hd drive rate data ht hc ref hw zero
  change 6*k^4*(|w-x σ.l| - R) ≤ (c^2*R)^3 at z
  have m : R^3 ≤ R := by nlinarith [mul_nonneg (sq_nonneg R) (sub_nonneg.mpr l)]
  rw [add_mul,one_mul,div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left m (show 0 ≤ c^6 by positivity)]


/-! ## B. Interior persistence -/

/-- A small enough error keeps the zero strictly inside both electrodes. -/
lemma openPersist (ht : t ∈ Icc 0 T) (hc : 0 ≤ c) (ref : Charge.Reference σ k d x a y B (E t))
    (margin : let R := (p+t*v)*exp (c*t)
              (c^2*R)^3 < 6*k^4*(min (x σ.l) (d-x σ.l) - R)) :
    let R := (p+t*v)*exp (c*t)
    ∃ w ∈ Ioo 0 d, H t w = 0 ∧ (∀ z ∈ Icc 0 d, H t z = 0 → z = w) ∧
      6*k^4*(|w-x σ.l| - R) ≤ (c^2*R)^3 := by
  let R := (p+t*v)*exp (c*t)
  change (c^2*R)^3 < 6*k^4*(min (x σ.l) (d-x σ.l) - R) at margin
  have m {j : ℝ} (hj : j ∈ Icc (L t) (U t)) := propagate f g hd drive rate data ht hc hj
  have u := f.cover t ht
  have h := g.cover t ht
  obtain ⟨i,hi,_⟩ := u.full 0 (left_mem_Icc.mpr hd.le)
  have hr : 0 ≤ R := (abs_nonneg _).trans (m hi)
  have hk := ref.join.right.amplitude
  have kg : 0 < 6*k^4 := by positivity
  have gap := lt_of_mul_lt_mul_left
    (show 6*k^4*0 < 6*k^4*(min (x σ.l) (d-x σ.l) - R) by
      rw [mul_zero]
      exact lt_of_le_of_lt (by positivity) margin) kg.le
  have sides := lt_min_iff.mp (sub_pos.mp gap)
  have zero := ref.left 0 (left_mem_Icc.mpr σ.hl.le)
  rw [ref.join.left.origin,sub_zero,ref.join.traces.1,neg_zero] at zero
  have test (z : ℝ) (hz : z ∈ Icc 0 d)
      (dist : min (x σ.l) (d-x σ.l) - R ≤ |z-x σ.l|) :
      ∃ w, |z-w| ≤ R ∧ c^2*R < |E t z| ∧ |E t z - H t w| ≤ c^2*R := by
    obtain ⟨j,hj,e⟩ := u.full z hz
    refine ⟨Y j t,by rw [← e]; exact m hj,?_,?_⟩
    · by_contra! le
      exact (not_lt_of_ge (((Charge.inverse ref hz).trans
        (pow_le_pow_left₀ (abs_nonneg _) le 3)) |>.trans' (mul_le_mul_of_nonneg_left dist kg.le)))
        margin
    · rw [← e,u.law j hj,h.law j hj,abs_sub_comm,
        show 2*(j-s t)-2*(j-r t) = 2*(r t-s t) by ring]
      exact openForce f g hd drive rate data ht hc
  have neg : H t 0 < 0 := by
    obtain ⟨w,mv,far,err⟩ := test R ⟨hr,by linarith [sides.1,sides.2]⟩
      (by linarith [min_le_left (x σ.l) (d-x σ.l),neg_le_abs (R-x σ.l)])
    rw [abs_of_nonpos ((u.mono sides.1.le).trans_eq zero)] at far
    exact lt_of_le_of_lt (h.mono (show 0 ≤ w by linarith [(abs_le.mp mv).2]))
      (by linarith [(abs_le.mp err).1])
  have pos : 0 < H t d := by
    obtain ⟨w,mv,far,err⟩ := test (d-R) ⟨by linarith [sides.1,sides.2],by linarith⟩
      (by linarith [min_le_right (x σ.l) (d-x σ.l),le_abs_self (d-R-x σ.l)])
    rw [abs_of_nonneg (zero ▸ u.mono (show x σ.l ≤ d-R by linarith [sides.2]) :
      0 ≤ E t (d-R))] at far
    exact lt_of_lt_of_le (by linarith [(abs_le.mp err).2] : 0 < H t w)
      (h.mono (by linarith [(abs_le.mp mv).1]))
  obtain ⟨w,hw,z⟩ := intermediate_value_Icc hd.le h.cont.continuousOn
    (show (0:ℝ) ∈ Icc (H t 0) (H t d) from ⟨neg.le,pos.le⟩)
  exact ⟨w,⟨hw.1.lt_of_ne (fun e => neg.ne (e ▸ z)),hw.2.lt_of_ne (fun e => pos.ne' (e ▸ z))⟩,
    z,fun _ ha e => h.unique ha hw (e.trans z.symm),
    openTracking f g hd drive rate data ht hc ref hw z⟩

omit data in
/-- Initial profiles and electrode speeds suffice on any continuous
pair of common label boundaries, with no trajectory continuation past exit. -/
lemma boundaryStability (hl : ContinuousOn L (Icc 0 T)) (hu : ContinuousOn U (Icc 0 T))
    (hp : 0 ≤ p)
    (init : ∀ i ∈ Icc (L 0) (U 0), |X i 0 - Y i 0| ≤ p ∧ |V i 0 - W i 0| ≤ v)
    (edge : ∀ u ∈ Icc 0 T, ∀ i, i = L u ∨ i = U u → |V i u - W i u| ≤ v)
    (ht : t ∈ Icc 0 T) (hc : 0 ≤ c) (ref : Charge.Reference σ k d x a y B (E t))
    (margin : let R := (p+t*v)*exp (c*t)
              (c^2*R)^3 < 6*k^4*(min (x σ.l) (d-x σ.l) - R)) :
    let R := (p+t*v)*exp (c*t)
    ∃ w ∈ Ioo 0 d, H t w = 0 ∧ (∀ z ∈ Icc 0 d, H t z = 0 → z = w) ∧
      6*k^4*(|w-x σ.l| - R) ≤ (c^2*R)^3 :=
  openPersist f g hd drive rate (fromBoundary f g hd hl hu hp init edge) ht hc ref margin

end TwoStream.Rank
