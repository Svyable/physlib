/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.KineticTracking
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Persistence of the electric field zero
A strict initial error budget ensures interior existence and uniqueness at observation time.

## i. Overview

The kinetic comparison preserves enough density for strict monotonicity.
Distance to either electrode converts the reference density floor to a sign
margin. In the separate singular regime a pure slow branch attains the
cubic inverse law exactly.

## ii. Key results

* `persistence` proves existence, uniqueness and tracking together.
* `pure` gives equality on a pure cold branch.

## iii. Table of contents

- A. Interior persistence
- B. Exact cold branch

## iv. References

The regular and singular estimates are in KineticTracking and SingularTracking.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Kinetic
open Set Real

/-! ## A. Interior persistence -/

variable {T d V L ε t q μ : ℝ} {f g : Phase → ℝ} {E H : ℝ → ℝ → ℝ}

/-- If the error radius is smaller than both electrode distances, every
competing zero coincides with the unique interior zero constructed here. -/
lemma persistence (h : Comparison T d V L f g E H) (hd : 0 < d) (hv : 0 < V)
    (he : 0 ≤ ε)
    (initial : ∀ x ∈ Icc 0 d, ∀ v ∈ Icc (-V) V, |f (0,x,v)-g (0,x,v)| ≤ ε)
    (ht : t ∈ Icc 0 T) (hq : q ∈ Ioo 0 d) (eq : E t q = 0)
    (hm : 0 < μ) (floor : ∀ z ∈ Icc 0 d, μ ≤ mass f V t z)
    (small : d*(2*V*(ε * exp (d*(2*V)*L*t))) < μ * min q (d-q)) :
    ∃ r ∈ Ioo 0 d, H t r = 0 ∧ μ*|r-q| ≤ d*(2*V*(ε * exp (d*(2*V)*L*t))) ∧
      ∀ y ∈ Icc 0 d, H t y = 0 → y = r := by
  let δ := 2*V*(ε * exp (d*(2*V)*L*t))
  change d*δ < _ at small
  have left := small.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hm.le)
  have right := small.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) hm.le)
  have slack : δ < μ := by
    apply lt_of_mul_lt_mul_left _ hd.le
    exact left.trans ((mul_lt_mul_of_pos_left hq.2 hm).trans_eq (mul_comm _ _))
  have err (x) (hx : x ∈ Icc 0 d) (v) (hu : v ∈ Icc (-V) V) :=
    stability h hd hv he initial ht hx hu
  have diff (x) (hx : x ∈ Icc 0 d) : |E t x - H t x| ≤ d*δ :=
    field h.first h.second hd hv ht (h.voltage t ht) err hx
  have pos (x) (hx : x ∈ Icc 0 d) : μ-δ ≤ mass g V t x := by
    have z : |mass f V t x - mass g V t x| ≤ δ :=
      massBound h.first.cont h.second.cont hv (err x hx)
    linarith [floor x hx,(abs_le.mp z).2]
  have inc : StrictMonoOn (H t) (Icc 0 d) := by
    intro x hx y hy l
    have e := lower h.second ht hx hy l.le (fun z hz =>
      pos z (Icc_subset_Icc hx.1 hy.2 hz))
    exact sub_pos.mp ((mul_pos (sub_pos.mpr slack) (sub_pos.mpr l)).trans_le e)
  have a := left_mem_Icc.mpr hd.le
  have b := right_mem_Icc.mpr hd.le
  have c := Ioo_subset_Icc_self hq
  have lo : H t 0 < 0 := by
    have z := lower h.first ht a c hq.1.le
      (fun x hx => floor x ⟨hx.1,hx.2.trans hq.2.le⟩)
    linarith [(abs_le.mp (diff 0 a)).1]
  have hi : 0 < H t d := by
    have z := lower h.first ht c b hq.2.le
      (fun x hx => floor x ⟨hq.1.le.trans hx.1,hx.2⟩)
    linarith [(abs_le.mp (diff d b)).2]
  obtain ⟨r,hr,zero⟩ := intermediate_value_Icc hd.le (h.second.field t ht).continuousOn
    (show (0:ℝ) ∈ Icc (H t 0) (H t d) from ⟨lo.le,hi.le⟩)
  refine ⟨r,⟨hr.1.lt_of_ne (fun e => lo.ne (e ▸ zero)),
    hr.2.lt_of_ne (fun e => hi.ne' (e ▸ zero))⟩,zero,?_,
    fun y hy ey => inc.injOn hy hr (ey.trans zero.symm)⟩
  apply tracking h hd hv he initial ht c hr eq zero
  intro z hz
  exact floor z (uIcc_subset_Icc c hr hz)

/-! ## B. Exact cold branch -/

/-- Equality in the branch estimate for a pure slow stream with zero trace. -/
lemma pure {p : Profile} {k U : ℝ} {x a : ℝ → ℝ} (h : Branch p k U x a)
    (m : p.m = 0) (r : p.r = 0) (zero : a 0 = 0) {u : ℝ} (hu : u ∈ Icc 0 U) :
    6*k^4*x u = a u^3 := by
  rcases hu.1.eq_or_lt with e | e
  · simp [← e,h.origin,zero]
  let F := fun z => a z^3 - 6*k^4*x z
  have c : ContinuousOn F (Icc 0 u) :=
    ((h.ca.pow 3).sub (h.cx.const_mul _)).mono (Icc_subset_Icc_right hu.2)
  have df (z : ℝ) (hz : z ∈ Ioo 0 u) : HasDerivAt F 0 z := by
    have v : z ∈ Ioo 0 U := ⟨hz.1,hz.2.trans_le hu.2⟩
    have w := (((h.da z v).hasDerivAt.pow 3).fun_sub
      ((h.dx z v).hasDerivAt.const_mul (6*k^4)))
    have id : 3*a z^2*deriv a z - 6*k^4*deriv x z = 0 := by
      rw [h.density v,h.invariant (Ioo_subset_Icc_self v),zero,mul_pow,p.critical_sq,
        r,Profile.slow,m]
      have := hz.1
      simp only [zero_mul,zero_div,zero_add,add_zero,zero_pow (by decide : 2 ≠ 0)]
      field_simp
      ring
    rw [← id]
    simpa using! w
  obtain ⟨z,hz,w⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) e c df
  have j := (eq_div_iff (sub_pos.mpr e).ne').mp w
  simp only [F,h.origin,zero] at j
  linarith

end TwoStream.Kinetic
