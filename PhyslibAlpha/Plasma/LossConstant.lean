/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.LossSharpness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp constants for symmetric loss
Separate the fixed perturbation ratio from the uniform spacing estimate.

## i. Overview

For the pair in LossSharpness the best ratio is approached at zero.
For general symmetric loss, compare the two left cutoffs through the
stationary middle label. Only the less depleted sheet needs spacing
on the interval between cutoffs.

## ii. Key results

* `ratio_optimal` determines the exact supremum for the fixed pair.
* `Run.bound` gives the uniform estimate in terms of initial error.

## iii. Table of contents

- A. Fixed ratio
- B. Centered sheets

## iv. References

LossSharpness provides the initial maximum and ExitExposure the gap identity.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Charge.Mirror
open Set

/-! ## A. Fixed ratio -/

/-- Cubed prefactor for comparing perturbations e and e/16. -/
def ratioConstant : ℝ := 16/15*(1-(1/16 : ℝ)^((3:ℝ)⁻¹))^3

private lemma roots (x : ℝ) (hx : 0 ≤ x) : (x^((3:ℝ)⁻¹))^3 = x := by
  simpa using Real.rpow_inv_natCast_pow hx (by decide : 3 ≠ 0)

private lemma squeeze {e : ℝ} (he : 0 < e) (h : e ≤ 1/4) :
    let x := (1/16 : ℝ)^((3:ℝ)⁻¹)
    let y := e^((3:ℝ)⁻¹)
    (1-e-x)*y ≤ discrepancy e ∧ discrepancy e < (1-x)*y := by
  intro x y
  let a := loss e (1/2)
  let b := loss (e/16) (1/2)
  have X : x^3 = 1/16 := roots _ (by norm_num)
  have Y : y^3 = e := roots _ he.le
  have nx : 0 < x := by unfold x; positivity
  have ny : 0 < y := by unfold y; positivity
  have A : (1+e)*a^3 = e := loss_identity he.le
  have B : (1+e/16)*b^3 = e/16 := loss_identity (by positivity)
  have nb : 0 < b := (attainment he h).2.2.1
  have na : 0 < a := by
    have q : 0 < a-b := (attainment he h).2.2.2.1
    linarith
  have lt : a < y := (pow_lt_pow_iff_left₀ na.le ny.le (by decide : 3 ≠ 0)).mp
    (by linarith [mul_pos he (pow_pos na 3)])
  have xb : x*a ≤ b := by
    apply (pow_le_pow_iff_left₀ (by positivity) nb.le (by decide : 3 ≠ 0)).mp
    rw [mul_pow,X]
    apply le_of_mul_le_mul_left _ (show 0 < 1+e by positivity)
    linarith [mul_pos he (pow_pos nb 3)]
  have by' : b ≤ x*y := by
    apply (pow_le_pow_iff_left₀ nb.le (by positivity) (by decide : 3 ≠ 0)).mp
    rw [mul_pow,X,Y]
    linarith [mul_pos he (pow_pos nb 3)]
  have ya : y ≤ (1+e)*a := by
    apply (pow_le_pow_iff_left₀ ny.le (by positivity) (by decide : 3 ≠ 0)).mp
    rw [mul_pow,Y]
    calc
      e = (1+e)*a^3 := A.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg e,pow_pos he 3]) (by positivity)
  have one : x < 1 := (pow_lt_pow_iff_left₀ nx.le zero_le_one
    (by decide : 3 ≠ 0)).mp (by linarith)
  change (1-e-x)*y ≤ a-b ∧ a-b < (1-x)*y
  exact ⟨by linarith [mul_lt_mul_of_pos_left lt he],
    by linarith [mul_lt_mul_of_pos_left lt (sub_pos.mpr one)]⟩

/-- The least cubed constant for the actual initial sup distance of the fixed
pair. No positive perturbation attains this supremum. -/
lemma ratio_optimal :
    let S := {z : ℝ | ∃ e ∈ Ioc (0:ℝ) (1/4), z = discrepancy e ^ 3 / (15*e/16)}
    IsLUB S ratioConstant ∧ ratioConstant ∉ S := by
  intro S
  let x := (1/16 : ℝ)^((3:ℝ)⁻¹)
  have strict (z : ℝ) (hz : z ∈ S) : z < ratioConstant := by
    obtain ⟨e,⟨he,h⟩,rfl⟩ := hz
    have a := pow_lt_pow_left₀ (squeeze he h).2 (attainment he h).2.2.2.1.le
      (by decide : 3 ≠ 0)
    rw [mul_pow,roots e he.le] at a
    rw [div_lt_iff₀ (by positivity),ratioConstant]
    linarith
  refine ⟨⟨fun z hz => (strict z hz).le,?_⟩,fun h => (strict _ h).false⟩
  intro b hb
  by_contra! lt
  have cont : Continuous (fun e : ℝ => 16/15*(1-e-x)^3) := by fun_prop
  have t : b < 16/15*(1-(0:ℝ)-x)^3 := by rw [sub_zero]; exact lt
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt continuous_const cont).mem_nhds t)
  let e := min (δ/2) (1/4)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have h : e ≤ 1/4 := min_le_right _ _
  have low : b < 16/15*(1-e-x)^3 := sub (show e ∈ Metric.ball (0:ℝ) δ by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos he]
    linarith [show e ≤ δ/2 from min_le_left _ _])
  have u : discrepancy e ^ 3 / (15*e/16) ≤ b := hb ⟨e,⟨he,h⟩,rfl⟩
  rw [div_le_iff₀ (by positivity)] at u
  have a := (Odd.strictMono_pow (by decide : Odd 3)).monotone (squeeze he h).1
  rw [mul_pow,roots e he.le] at a
  unfold x at low
  linarith [mul_lt_mul_of_pos_right low he]

/-! ## B. Centered sheets -/

/-- Symmetric loss and a fixed center, with order-three spacing at observation. -/
structure Run (l : ℝ → ℝ) (P V : ℝ → ℝ → ℝ) : Prop where
  law : ∃ A J, Absorbing 2 2 (1/2) (fun _ => 0) l (fun t => 2-l t) A P V J
  start : l 0 = 0
  center : ∀ t ∈ Icc (0:ℝ) (1/2), P t 1 = 1 ∧ V t 1 = 0
  space : ∀ i j, 0 ≤ i → i < j → j ≤ 2 →
    (j-i)^3 ≤ 4*|profile (P 0) (V 0) (1/2) j - profile (P 0) (V 0) (1/2) i|

variable {l m : ℝ → ℝ} {P Q V W : ℝ → ℝ → ℝ} {p : ℝ}

private lemma excess (f : Run l P V) (g : Run m Q W)
    (pos : ∀ i ∈ Icc (0:ℝ) 2, |P 0 i-Q 0 i| ≤ p)
    (vel : V 0 = W 0) (lt : l (1/2) < m (1/2)) :
    (m (1/2)-l (1/2))^3 ≤ 4*p := by
  obtain ⟨A,J,a⟩ := f.law
  obtain ⟨G,K,b⟩ := g.law
  have h : (0:ℝ) ≤ 1/2 := by norm_num
  have et := right_mem_Icc.mpr h
  have u := a _ et
  have v := b _ et
  have o := u.data _ et
  have q := v.data _ et
  have i := left_mem_Icc.mpr o.live
  have j := left_mem_Icc.mpr q.live
  have k : m (1/2) ∈ Icc (l (1/2)) (2-l (1/2)) := ⟨lt.le,by linarith [q.live]⟩
  have r := u.profile_gap h i k
  have s := f.space _ _ o.nonneg lt (v.labels h j).2
  rw [r,abs_of_pos (sub_pos.mpr (u.order _ et i k lt))] at s
  have y := u.profile_gap h k (show (1:ℝ) ∈ Icc (l (1/2)) (2-l (1/2)) by
    constructor <;> linarith [o.live])
  have z := v.profile_gap h j (show (1:ℝ) ∈ Icc (m (1/2)) (2-m (1/2)) by
    constructor <;> linarith [q.live])
  unfold profile at y z
  rw [vel] at y
  linarith [(f.center _ et).1,(g.center _ et).1,(f.center _ (left_mem_Icc.mpr h)).1,
    (g.center _ (left_mem_Icc.mpr h)).1,q.left_pin (o.nonneg.trans_lt lt),
    (o.inside (u.labels h i)).1,abs_le.mp (pos _ (v.labels h j))]

/-- Equal initial velocities give the uniform cubed constant four. -/
lemma Run.bound (f : Run l P V) (g : Run m Q W)
    (pos : ∀ i ∈ Icc (0:ℝ) 2, |P 0 i-Q 0 i| ≤ p)
    (vel : V 0 = W 0) : |l (1/2)-m (1/2)|^3 ≤ 4*p := by
  rcases lt_trichotomy (l (1/2)) (m (1/2)) with lt | eq | gt
  · rw [abs_sub_comm,abs_of_pos (sub_pos.mpr lt)]
    exact excess f g pos vel lt
  · rw [eq,sub_self,abs_zero,zero_pow (by decide : 3 ≠ 0)]
    exact mul_nonneg (by norm_num) ((abs_nonneg _).trans (pos 0 (by constructor <;> norm_num)))
  rw [abs_of_pos (sub_pos.mpr gt)]
  exact excess g f (fun i hi => (abs_sub_comm _ _).le.trans (pos i hi)) vel.symm gt

end TwoStream.Charge.Mirror
