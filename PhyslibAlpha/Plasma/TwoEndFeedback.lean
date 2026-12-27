/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.ShiftEquation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-sided clipping and the displacement equation
Construct translations of a cubic sheet with a narrow rising right edge.

## i. Overview

Clipping at both electrodes is nonexpansive. Away from two short label
intervals the displacement is unchanged, so the mean force still approaches
the full linear feedback.

## ii. Key results

* `solve` constructs the displacement.
* `Motion.near` bounds the error from clipping both ends.

## iii. Table of contents

- A. Clipped displacement
- B. Dynamics
- C. Two boundary layers

## iv. References

See DoubleShift for the underlying comparison estimates.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Charge.Moving.Both
open Set Real MeasureTheory Mirror

local notation "τ" => (1/2 : ℝ)
local notation "I" => Icc (0:ℝ) τ

/-! ## A. Clipped displacement -/

/-- Lift the last h³ labels without changing acceleration. -/
def liftEdge (h i : ℝ) := max 0 (i-(2-h^3))

/-- Free profile at zero displacement. -/
def shape (h t i : ℝ) := base t i + liftEdge h i

/-- Translation before absorption. -/
def path (h : ℝ) (b : ℝ → ℝ) (t i : ℝ) := shape h t i-b t

/-- Recorded displacement relative to the reference with the same edge. -/
def delta (h t z i : ℝ) := clip (shape h t) i - clip (fun j => shape h t j-z) i

/-- Average relative displacement over all charge labels. -/
def fieldShift (h t z : ℝ) := (∫ i in (0:ℝ)..2, delta h t z i)/2

lemma upper_base {i t : ℝ} (ht : t ∈ I) (hi : i ∈ Icc (0:ℝ) 2) :
    base t i ≤ 2-(2-i)/2-(τ-t)/2 := by
  have a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hi.1 hi.2 2) hi.1
  unfold base
  linarith [mul_le_mul_of_nonneg_left hi.2 ht.1,
    mul_nonneg ht.1 (sub_nonneg.mpr ht.2),mul_le_mul_of_nonneg_left hi.2 (sq_nonneg (1/2-t)),
    mul_le_mul_of_nonneg_right (show i^3 ≤ 4*i by linarith) ht.1]

private lemma clip_lip (u x y : ℝ) :
    |max 0 (min 2 (u-x))-max 0 (min 2 (u-y))| ≤ |x-y| := by
  have a (s t : ℝ) : |max 0 s-max 0 t| ≤ |s-t| := by
    have j := abs_le.mp (le_refl |s-t|)
    simp only [max_def]
    split_ifs <;> exact abs_le.mpr ⟨by linarith,by linarith⟩
  apply (a _ _).trans
  have j := abs_le.mp (le_refl |x-y|)
  simp only [min_def]
  split_ifs <;> exact abs_le.mpr ⟨by linarith,by linarith⟩

private lemma dc (h t z : ℝ) : Continuous (delta h t z) := by
  unfold delta clip shape base liftEdge
  fun_prop

lemma feedback (h : ℝ) : Feedback (fieldShift h) := by
  constructor
  · intro b c
    apply Continuous.div_const
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry delta clip shape base liftEdge
    fun_prop
  intro t x y
  unfold fieldShift
  rw [← sub_div,← intervalIntegral.integral_sub ((dc h t x).intervalIntegrable _ _)
    ((dc h t y).intervalIntegrable _ _),abs_div,abs_of_pos (two_pos : (0:ℝ) < 2),
    div_le_iff₀ two_pos]
  have a := mean ((dc h t x).fun_sub (dc h t y)) two_pos.le (M := |x-y|) (by
    intro i _
    unfold delta
    rw [abs_sub_comm,sub_sub_sub_cancel_left]
    exact clip_lip _ _ _)
  linarith

private lemma force_bd (h t z : ℝ) : |fieldShift h t z| ≤ |z| := by
  have a : fieldShift h t 0 = 0 := by simp [fieldShift,delta]
  simpa [a] using (feedback h).lip t z 0

/-! ## B. Dynamics -/

/-- Translation at prescribed initial offset and zero relative speed. -/
structure Motion (h p : ℝ) (b v : ℝ → ℝ) : Prop where
  start : b 0 = p
  rest : v 0 = 0
  motion : ∀ t ∈ I, HasDerivWithinAt b (v t) I t
  accel : ∀ t ∈ I, HasDerivWithinAt v (fieldShift h t (b t)) I t

lemma solve (h p : ℝ) : ∃ b v, Motion h p b v := by
  obtain ⟨b,v,s,r,m,a⟩ := (feedback h).solve p
  exact ⟨b,v,s,r,m,a⟩

variable {h p : ℝ} {b v : ℝ → ℝ} (y : Motion h p b v) (hp : 0 ≤ p)

include y hp

lemma Motion.bounds (t : ℝ) (ht : t ∈ I) : p/2 ≤ b t ∧ b t ≤ 2*p ∧ |v t| ≤ p := by
  have a (s : ℝ) (hs : s ∈ I) : |b s| ≤ 2*p := by
    have z := Moving.compare y.motion y.accel y.rest
      (M := 0) (fun u _ => by simpa using force_bd h u (b u)) s hs
    rw [y.start,abs_of_nonneg hp] at z
    linarith
  have w (s : ℝ) (hs : s ∈ I) : |v s| ≤ p := by
    have j := half y.accel (fun u hu => (force_bd h u _).trans (a u hu)) s hs
    rw [y.rest,abs_zero] at j
    linarith
  have z := half (fun u hu => (y.motion u hu).sub_const p) w t ht
  simp only [y.start,sub_self,abs_zero] at z
  exact ⟨by linarith [(abs_le.mp z).1],(le_abs_self _).trans (a t ht),w t ht⟩

lemma Motion.mono : MonotoneOn b I := by
  apply increasing y.motion
  have m := increasing y.accel (by
    intro t ht
    apply div_nonneg _ two_pos.le
    apply intervalIntegral.integral_nonneg two_pos.le
    intro i _
    exact sub_nonneg.mpr (max_le_max le_rfl (min_le_min le_rfl
      (sub_le_self _ (by linarith [(y.bounds hp t ht).1] : 0 ≤ b t)))))
  exact fun t ht => y.rest.ge.trans (m (left_mem_Icc.mpr (by norm_num)) ht ht.1)


/-! ## C. Two boundary layers -/

omit y hp in
lemma edge_zero {i : ℝ} (hh : h ∈ Ioc (0:ℝ) (1/4)) (hi : i ≤ 2-h) :
    liftEdge h i = 0 := by
  have k := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.1.le hh.2 2) hh.1.le
  exact max_eq_left (by linarith [hh.1] : i-(2-h^3) ≤ 0)

private lemma core (hh : h ∈ Ioc (0:ℝ) (1/4)) (scale : p = h^3/16)
    {t i : ℝ} (ht : t ∈ I) (hi : i ∈ Icc h (2-h)) : delta h t (b t) i = b t := by
  have a := y.bounds hp t ht
  have j : i ∈ Icc (0:ℝ) 2 := ⟨hh.1.le.trans hi.1,by linarith [hi.2,hh.1]⟩
  have u : base t i ≤ 2 := by linarith [upper_base ht j,j.2,ht.2]
  have l : b t ≤ base t i := by
    linarith [base_lower ht j.1,pow_le_pow_left₀ hh.1.le hi.1 3]
  unfold delta clip shape
  dsimp only
  rw [edge_zero hh hi.2,add_zero,min_eq_right u,max_eq_right (by linarith : 0 ≤ base t i),
    min_eq_right (by linarith : base t i-b t ≤ 2),max_eq_right (sub_nonneg.mpr l)]
  ring

private lemma deficit (hh : h ∈ Ioc (0:ℝ) (1/4)) (scale : p = h^3/16)
    (t : ℝ) (ht : t ∈ I) : |fieldShift h t (b t)-b t| ≤ 4*h*p := by
  let f (i : ℝ) := delta h t (b t) i-b t
  have c : Continuous f := (dc h t (b t)).sub continuous_const
  have w (i : ℝ) : |f i| ≤ 4*p := by
    have d := clip_lip (shape h t i) 0 (b t)
    rw [sub_zero,zero_sub,abs_neg] at d
    have j : |delta h t (b t) i| ≤ |b t| := d
    have a := y.bounds hp t ht
    rw [abs_of_nonneg (by linarith : 0 ≤ b t)] at j
    unfold f
    exact abs_le.mpr ⟨by linarith [abs_le.mp j],by linarith [abs_le.mp j]⟩
  have eq : (∫ i in h..2-h, f i) = 0 := by
    have z : (∫ i in h..2-h, f i) = ∫ _ in h..2-h, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (by linarith [hh.2] : h ≤ 2-h)]
      exact fun _ hi => sub_eq_zero.mpr (core y hp hh scale ht hi)
    simpa using z
  have left := mean c hh.1.le (fun i _ => w i)
  have right := mean c (show 2-h ≤ 2 by linarith [hh.1]) (fun i _ => w i)
  have a : |∫ i in (0:ℝ)..2, f i| ≤ 8*h*p := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 h)
      (c.intervalIntegrable h 2),← intervalIntegral.integral_add_adjacent_intervals
      (c.intervalIntegrable h (2-h)) (c.intervalIntegrable (2-h) 2),eq]
    exact abs_le.mpr ⟨by linarith [abs_le.mp left,abs_le.mp right],
      by linarith [abs_le.mp left,abs_le.mp right]⟩
  unfold f at a
  rw [intervalIntegral.integral_sub ((dc h t (b t)).intervalIntegrable _ _)
    intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul] at a
  unfold fieldShift
  exact abs_le.mpr ⟨by linarith [abs_le.mp a],by linarith [abs_le.mp a]⟩

/-- The two short clipped layers cost at most 2h in relative displacement. -/
lemma Motion.near (hh : h ∈ Ioc (0:ℝ) (1/4)) (scale : p = h^3/16) :
    p*cosh τ-2*h*p ≤ b τ := by
  have z := Moving.compare (fun t ht => (y.motion t ht).fun_sub
    (envelopes one_pos p 0 t).1.hasDerivWithinAt)
    (fun t ht => (y.accel t ht).fun_sub (envelopes one_pos p 0 t).2.hasDerivWithinAt)
    (by simp [y.rest,rate]) (M := 4*h*p) (by
      intro t ht
      rw [one_pow,one_mul]
      linarith [abs_sub_le (fieldShift h t (b t)) (b t) (radius 1 p 0 t),
        deficit y hp hh scale t ht])
    τ (right_mem_Icc.mpr (by norm_num))
  simp [radius,y.start] at z
  linarith [neg_le_abs (b τ-p*cosh τ),mul_nonneg hh.1.le hp]

end TwoStream.Charge.Moving.Both
