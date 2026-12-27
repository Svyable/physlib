/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.CubicEscape
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamical sharpness of cubic-root electrode loss
Both sheets lose positive charge from both ends at a common fixed time.

## i. Overview

Compare perturbations e and e/16 with identical velocity. The initial
maximum error p is 15e/16. The cube of the difference in losses lies
between p/15 and 16p/15. The reference separation constant is uniform.

## ii. Key results

* `spacing` verifies the order-three hypothesis of ReferenceLoss.
* `attainment` constructs absorbing pairs at every sufficiently small scale.
* `optimal` rules out every larger real exponent.

## iii. Table of contents

- A. Reference spacing
- B. Attainment
- C. Optimality

## iv. References

CubicEscape supplies the explicit solutions to the prefix equations.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Charge.Mirror
open Set

/-! ## A. Reference spacing -/

private lemma cubeGap {x y : ℝ} (hx : 0 ≤ x) (xy : x ≤ y) :
    (y-x)^3 ≤ y^3-x^3 := by
  linarith [mul_nonneg (mul_nonneg hx (hx.trans xy)) (sub_nonneg.mpr xy)]

private lemma gap {i j : ℝ} (hi : 0 ≤ i) (ij : i < j) (hj : j ≤ 2) :
    (j-i)^3 ≤ 4*(mode j-mode i) := by
  let x := min j 1 - min i 1
  let y := min (2-i) 1 - min (2-j) 1
  have a := cubeGap (le_min hi zero_le_one) (min_le_min_right 1 ij.le)
  have b := cubeGap (le_min (sub_nonneg.mpr hj) zero_le_one)
    (min_le_min_right 1 (sub_le_sub_left ij.le 2))
  have parts (z : ℝ) : min z 1 - min (2-z) 1 = z-1 := by
    rcases le_total z 1 with h | h
    · rw [min_eq_left h,min_eq_right (by linarith : 1 ≤ 2-z)]
    rw [min_eq_right h,min_eq_left (by linarith : 2-z ≤ 1)]
    ring
  have eq : j-i = x+y := by unfold x y; linarith [parts i,parts j]
  have c : (x+y)^3 ≤ 4*(x^3+y^3) := by
    linarith [mul_nonneg (show 0 ≤ x+y by linarith) (sq_nonneg (x-y))]
  rw [eq]
  refine c.trans ?_
  unfold x y mode
  linarith

/-- A single separation constant works for every reference in the family. -/
lemma spacing {e : ℝ} (he : 0 ≤ e) (small : e ≤ 1/4) (i j : ℝ)
    (hi : 0 ≤ i) (ij : i < j) (hj : j ≤ 2) :
    (j-i)^3 ≤ 4*|profile (clip (path e 0)) (speed 0) (1/2) j -
      profile (clip (path e 0)) (speed 0) (1/2) i| := by
  · have eq (x : ℝ) (hx : x ∈ Icc (0:ℝ) 2) :
        profile (clip (path e 0)) (speed 0) (1/2) x = 9/8+(1+e)*mode x := by
      have h : x ∈ Icc (loss e 0) (2-loss e 0) := by
        rw [initial he small,sub_zero]; exact hx
      rw [profile,live (free he le_rfl) h,path,speed]
      ring
    rw [eq j ⟨hi.trans ij.le,hj⟩,eq i ⟨hi,ij.le.trans hj⟩]
    exact (gap hi ij hj).trans ((show 4*(mode j-mode i) ≤
      4*((9/8+(1+e)*mode j)-(9/8+(1+e)*mode i)) by
        have h : 0 ≤ mode j-mode i := by
          linarith [gap hi ij hj,pow_nonneg (sub_nonneg.mpr ij.le) 3]
        linarith [mul_nonneg he h]).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)))

/-! ## B. Attainment -/

/-- Membership in the common zero-voltage family with no initial losses. -/
def Starts (e : ℝ) : Prop :=
  Absorbing 2 2 (1/2) (fun _ => 0) (loss e) (fun t => 2-loss e t)
    (fun t => rank (path e t)) (fun t => clip (path e t)) speed
    (fun t => field (path e t)) ∧ loss e 0 = 0

/-- The left and right discrepancies agree by reflection. -/
def discrepancy (e : ℝ) := loss e (1/2) - loss (e/16) (1/2)

/-- The initial error is attained at the leftmost label. -/
lemma maximum {e : ℝ} (he : 0 ≤ e) (small : e ≤ 1/4) :
    IsGreatest ((fun i => |clip (path e 0) i - clip (path (e/16) 0) i|) ''
      Icc (0:ℝ) 2) (15*e/16) := by
  have eq (a i : ℝ) (ha : 0 ≤ a) (sa : a ≤ 1/4) (hi : i ∈ Icc (0:ℝ) 2) :
      clip (path a 0) i = path a 0 i := by
    apply live (free ha le_rfl)
    change i ∈ Icc (loss a 0) (2-loss a 0)
    rw [initial ha sa,sub_zero]
    exact hi
  have err (i : ℝ) (hi : i ∈ Icc (0:ℝ) 2) :
      |clip (path e 0) i - clip (path (e/16) 0) i| = 15*e/16*|mode i| := by
    rw [eq e i he small hi,eq (e/16) i (by positivity) (by linarith) hi,
      show path e 0 i - path (e/16) 0 i = 15*e/16*mode i by unfold path; ring,
      abs_mul,abs_of_nonneg (by positivity : 0 ≤ 15*e/16)]
  constructor
  · have h := left_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 2)
    refine ⟨0,h,?_⟩
    dsimp only
    rw [err 0 h,lower (by norm_num)]
    norm_num
  rintro _ ⟨i,hi,rfl⟩
  dsimp only
  rw [err i hi]
  apply mul_le_of_le_one_right (by positivity)
  have a (z : ℝ) (hz : 0 ≤ z) : (min z 1)^3 ∈ Icc (0:ℝ) 1 :=
    ⟨pow_nonneg (le_min hz zero_le_one) _,pow_le_one₀ (le_min hz zero_le_one)
      (min_le_right _ _)⟩
  unfold mode
  obtain ⟨x,y⟩ := a i hi.1
  obtain ⟨u,v⟩ := a _ (sub_nonneg.mpr hi.2)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private lemma size {e : ℝ} (he : 0 < e) (small : e ≤ 1/4) :
    0 < loss e (1/2) ∧ e/2 ≤ loss e (1/2)^3 ∧ loss e (1/2)^3 ≤ e := by
  have h := loss_identity he.le
  have l : 0 ≤ loss e (1/2) := (bounds (free he.le (by norm_num : (0:ℝ) ≤ 1/2))).1
  have pos := l.lt_of_ne (by intro z; rw [← z] at h; linarith)
  exact ⟨pos,by linarith [mul_nonneg (show 0 ≤ 1-e by linarith) (pow_nonneg l 3)],
    by linarith [mul_nonneg he.le (pow_nonneg l 3)]⟩

/-- Positive escape in both flows with matching upper and lower cubic-root rates. -/
lemma attainment {e : ℝ} (he : 0 < e) (small : e ≤ 1/4) :
    Starts e ∧ Starts (e/16) ∧ 0 < loss (e/16) (1/2) ∧
      0 < discrepancy e ∧ e/16 ≤ discrepancy e ^ 3 ∧ discrepancy e ^ 3 ≤ e := by
  have h : 0 < e/16 := by positivity
  have s : e/16 ≤ 1/4 := by linarith
  obtain ⟨a,b,c⟩ := size he small
  obtain ⟨x,_,z⟩ := size h s
  have w : 2*loss (e/16) (1/2) ≤ loss e (1/2) :=
    (pow_le_pow_iff_left₀ (by positivity) a.le (by decide : 3 ≠ 0)).mp (by linarith)
  unfold discrepancy
  have d : 0 < loss e (1/2) - loss (e/16) (1/2) := by linarith
  refine ⟨⟨flow he.le,initial he.le small⟩,⟨flow h.le,initial h.le s⟩,x,d,?_,?_⟩
  · have r := pow_le_pow_left₀ (half_pos a).le
      (show loss e (1/2)/2 ≤ loss e (1/2)-loss (e/16) (1/2) by linarith) 3
    linarith
  exact (pow_le_pow_left₀ d.le (sub_le_self _ x.le) 3).trans c

/-! ## C. Optimality -/

/-- At arbitrarily small positive initial distance, two initially full
zero-voltage solutions violate any proposed stronger Hölder estimate.
Both use the identical initial velocity function `speed 0`. -/
lemma optimal {α C ε : ℝ} (ha : 1/3 < α) (hc : 0 ≤ C) (hp : 0 < ε) :
    ∃ e ∈ Ioc (0:ℝ) (1/4), Starts e ∧ Starts (e/16) ∧ 0 < loss (e/16) (1/2) ∧
      15*e/16 ∈ Ioo (0:ℝ) ε ∧
      IsGreatest ((fun i => |clip (path e 0) i - clip (path (e/16) 0) i|) ''
        Icc (0:ℝ) 2) (15*e/16) ∧ C*(15*e/16)^α < discrepancy e := by
  let β := α*3-1
  have bp : 0 < β := by unfold β; linarith
  let R := 1/(16*C^3+1)
  have rp : 0 < R := by unfold R; positivity
  let e := min (min ε (1/4)) (R ^ β⁻¹)
  have ep : 0 < e := lt_min (lt_min hp (by norm_num)) (Real.rpow_pos_of_pos rp _)
  have es : e ≤ 1/4 := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨f,g,l,d,low,_⟩ := attainment ep es
  refine ⟨e,⟨ep,es⟩,f,g,l,⟨by positivity,?_⟩,maximum ep.le es,?_⟩
  · linarith [show e ≤ ε from (min_le_left _ _).trans (min_le_left _ _)]
  have scale : e ^ β ≤ R := by
    have a := Real.rpow_le_rpow ep.le (show e ≤ R ^ β⁻¹ from min_le_right _ _) bp.le
    rwa [Real.rpow_inv_rpow rp.le bp.ne'] at a
  have h : C^3 * e ^ β < 1/16 := by
    refine (mul_le_mul_of_nonneg_left scale (pow_nonneg hc 3)).trans_lt ?_
    unfold R
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith
  have a : C*(15*e/16)^α ≤ C*e^α :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith)
      (by linarith)) hc
  refine a.trans_lt ((pow_lt_pow_iff_left₀ (by positivity) d.le
    (by decide : 3 ≠ 0)).mp (lt_of_lt_of_le ?_ low))
  rw [mul_pow,← Real.rpow_mul_natCast ep.le]
  norm_num only [Nat.cast_ofNat]
  rw [show α*3 = β+1 by unfold β; ring,Real.rpow_add ep,Real.rpow_one,← mul_assoc]
  linarith [mul_lt_mul_of_pos_right h ep]

end TwoStream.Charge.Mirror
