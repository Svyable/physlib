/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.FreeOffset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Persistence under common voltage

## i. Overview

Test the reference field one transport radius inside each electrode.
The cubic inverse estimate keeps these samples away from zero.
Their matched particles then force opposite signs at the electrodes.

## ii. Key results

* `Cover.unique` gives uniqueness from the charge labels.
* `persist` derives an interior zero and its error from the initial data.

## iii. Table of contents

- A. Charge labels
- B. Electrode margins

## iv. References

FreeOffset provides the transport and offset estimates.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Rank
open Set Real VirtualCathode

/-! ## A. Charge labels -/

variable {l b d : ℝ}

lemma Cover.unique {A Z : ℝ → ℝ} {u w z : ℝ} (f : Cover l b d u Z A)
    (hw : w ∈ Icc 0 d) (hz : z ∈ Icc 0 d) (eq : A w = A z) : w = z := by
  obtain ⟨i,hi,rfl⟩ := f.full w hw
  obtain ⟨j,hj,rfl⟩ := f.full z hz
  rw [f.law i hi,f.law j hj] at eq
  exact congrArg Z (by linarith : i = j)

/-! ## B. Electrode margins -/

variable {T t p v c k : ℝ} {r s x a y B : ℝ → ℝ} {σ : Shape}
    {X Y V W E H : ℝ → ℝ → ℝ}

/-- If the full displacement budget fits strictly on both sides of the
reference join, the perturbed zero exists and is unique in the gap. -/
lemma persist (f : Slab l b d T r X V E) (g : Slab l b d T s Y W H)
    (hd : 0 < d) (drive : sameDrive d T E H) (rate : 2*(b-l)/d ≤ c^2)
    (hp : ∀ i ∈ Icc l b, |X i 0 - Y i 0| ≤ p)
    (hv : ∀ i ∈ Icc l b, |V i 0 - W i 0| ≤ v)
    (ht : t ∈ Icc 0 T) (hc : 0 ≤ c) (ref : Charge.Reference σ k d x a y B (E t))
    (margin : let R := (p+t*v)*exp (c*t)
              (c^2*R)^3 < 6*k^4*(min (x σ.l) (d-x σ.l) - R)) :
    let R := (p+t*v)*exp (c*t)
    ∃ w ∈ Ioo 0 d, H t w = 0 ∧ (∀ z ∈ Icc 0 d, H t z = 0 → z = w) ∧
      6*k^4*(|w-x σ.l| - R) ≤ (c^2*R)^3 := by
  let R := (p+t*v)*exp (c*t)
  change (c^2*R)^3 < 6*k^4*(min (x σ.l) (d-x σ.l) - R) at margin
  have m {j : ℝ} (hj : j ∈ Icc l b) := transport f g hd drive rate hp hv ht hc hj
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
      exact forceBound f g hd drive rate hp hv ht hc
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
    z,fun _ ha e => h.unique ha hw (e.trans z.symm),tracking f g hd drive rate hp hv ht hc ref hw z⟩

end TwoStream.Rank
