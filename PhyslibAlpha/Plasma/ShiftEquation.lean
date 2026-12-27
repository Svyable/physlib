/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.MovingLoss
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Voltage feedback for a translated cubic profile
Construct the relative translation by a contraction on continuous time paths.

## i. Overview

The clipped first moment produces a Lipschitz force even at a cubic contact.
Only a short label interval contributes to the deviation from linear feedback.

## ii. Key results

* `solve` constructs the relative translation.
* `Shift.near` controls its deviation from the hyperbolic displacement.

## iii. Table of contents

- A. Clipped feedback
- B. Fixed point
- C. Comparison

## iv. References

See MovingLoss for the preceding comparison results.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Charge.Moving
open Set Real MeasureTheory

local notation "τ" => (1/2 : ℝ)
local notation "I" => Icc (0:ℝ) τ

/-! ## A. Clipped feedback -/

/-- Reference trajectory with a cubic left endpoint at observation. -/
def base (t i : ℝ) := i^3/4*(1/2+t)+(1/2-t)+(1/2-t)^2/2*i

/-- The average displacement after left absorption. -/
def force (t z : ℝ) := (∫ i in (0:ℝ)..2, min z (base t i))/2

lemma base_lower {t i : ℝ} (ht : t ∈ I) (hi : 0 ≤ i) : i^3/8 ≤ base t i := by
  unfold base
  linarith [ht.2,mul_nonneg ht.1 (pow_nonneg hi 3),mul_nonneg (sq_nonneg (1/2-t)) hi]

lemma mean {f : ℝ → ℝ} {a b M : ℝ} (c : Continuous f) (ab : a ≤ b)
    (u : ∀ i ∈ Icc a b, |f i| ≤ M) : |∫ i in a..b, f i| ≤ (b-a)*M :=
  (intervalIntegral.abs_integral_le_integral_abs ab).trans
    (Kinetic.integralBound ab (c.intervalIntegrable _ _) u)

private lemma lip (t x y : ℝ) : |force t x-force t y| ≤ |x-y| := by
  have c (z : ℝ) : Continuous (fun i => min z (base t i)) := by unfold base; fun_prop
  unfold force
  rw [← sub_div,← intervalIntegral.integral_sub ((c x).intervalIntegrable _ _)
    ((c y).intervalIntegrable _ _),abs_div,abs_of_pos (two_pos : (0:ℝ) < 2),div_le_iff₀ two_pos]
  have b := mean ((c x).fun_sub (c y)) two_pos.le (M := |x-y|) (by
    intro i _
    have g := abs_le.mp (le_refl |x-y|)
    simp only [min_def]
    split_ifs <;> exact abs_le.mpr ⟨by linarith,by linarith⟩)
  linarith

private lemma continuous_force {b : ℝ → ℝ} (c : Continuous b) :
    Continuous (fun t => force t (b t)) := by
  apply Continuous.div_const
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry base
  fun_prop

/-! ## B. Fixed point -/

/-- Relative displacement and speed with identical initial velocities. -/
structure Shift (p : ℝ) (b v : ℝ → ℝ) : Prop where
  start : b 0 = p
  rest : v 0 = 0
  motion : ∀ t ∈ I, HasDerivWithinAt b (v t) I t
  accel : ∀ t ∈ I, HasDerivWithinAt v (force t (b t)) I t

private def prim (f : ℝ → ℝ) (t : ℝ) := ∫ x in (0:ℝ)..t, f x

private lemma diff {f : ℝ → ℝ} (c : Continuous f) (t : ℝ) :
    HasDerivAt (prim f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

private lemma pc {f : ℝ → ℝ} (c : Continuous f) : Continuous (prim f) :=
  continuous_iff_continuousAt.mpr fun t => (diff c t).continuousAt

/-- Scalar feedback continuous on paths and nonexpansive in displacement. -/
structure Feedback (F : ℝ → ℝ → ℝ) : Prop where
  cont : ∀ {b : ℝ → ℝ}, Continuous b → Continuous (fun t => F t (b t))
  lip : ∀ t x y, |F t x-F t y| ≤ |x-y|

variable {F : ℝ → ℝ → ℝ} (H : Feedback F)

private def acc (F : ℝ → ℝ → ℝ) (x : C(↥I, ℝ)) (t : ℝ) :=
  F t (x (projIcc 0 τ (by norm_num) t))

include H in
private lemma ac (x : C(↥I, ℝ)) : Continuous (acc F x) :=
  H.cont (x.continuous.comp continuous_projIcc)

private def step (p : ℝ) (x : C(↥I, ℝ)) : C(↥I, ℝ) :=
  ⟨fun t => p + prim (prim (acc F x)) t,
    continuous_const.add ((pc (pc (ac H x))).comp continuous_subtypeVal)⟩

private lemma close {f g : ℝ → ℝ} {M : ℝ} (a : Continuous f) (b : Continuous g)
    (h : ∀ t ∈ I, |f t-g t| ≤ M) (t : ℝ) (ht : t ∈ I) :
    |prim f t-prim g t| ≤ M/2 := by
  unfold prim
  rw [← intervalIntegral.integral_sub (a.intervalIntegrable _ _) (b.intervalIntegrable _ _)]
  have z := (abs_nonneg _).trans (h t ht)
  exact (mean (a.fun_sub b) ht.1 (fun i hi => h i ⟨hi.1,hi.2.trans ht.2⟩)).trans
    (by linarith [mul_le_mul_of_nonneg_right ht.2 z])

private lemma contract (p : ℝ) : ContractingWith (1/4) (step H p) := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  simp only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  have u (s : ℝ) (_ : s ∈ I) : |acc F x s-acc F y s| ≤ dist x y := by
    apply (H.lip _ _ _).trans
    rw [← Real.dist_eq]
    exact ContinuousMap.dist_apply_le_dist _
  change dist (p + prim (prim (acc F x)) t) (p + prim (prim (acc F y)) t) ≤ _
  rw [Real.dist_eq,add_sub_add_left_eq_sub]
  exact (close (pc (ac H x)) (pc (ac H y)) (close (ac H x) (ac H y) u) t t.property).trans
    (by linarith)

include H in
/-- Solve the initial value problem for any nonexpansive force on the half interval. -/
lemma Feedback.solve (p : ℝ) : ∃ b v : ℝ → ℝ, b 0 = p ∧ v 0 = 0 ∧
    (∀ t ∈ I, HasDerivWithinAt b (v t) I t) ∧
    ∀ t ∈ I, HasDerivWithinAt v (F t (b t)) I t := by
  let x := ContractingWith.fixedPoint (step H p) (contract H p)
  have eq : step H p x = x := (contract H p).fixedPoint_isFixedPt
  refine ⟨fun t => p + prim (prim (acc F x)) t,prim (acc F x),by simp [prim],by simp [prim],
    fun t _ => ((diff (pc (ac H x)) t).const_add p).hasDerivWithinAt,?_⟩
  intro t ht
  have z : acc F x t = F t (p + prim (prim (acc F x)) t) := by
    unfold acc
    rw [projIcc_of_mem _ ht]
    exact congrArg (F t) (DFunLike.congr_fun eq.symm ⟨t,ht⟩)
  rw [← z]
  exact (diff (ac H x) t).hasDerivWithinAt


/-- The integral equation has a solution through the absorbing contact. -/
lemma solve (p : ℝ) : ∃ b v, Shift p b v := by
  have H : Feedback force := ⟨continuous_force,lip⟩
  obtain ⟨b,v,s,r,m,a⟩ := H.solve p
  exact ⟨b,v,s,r,m,a⟩

/-! ## C. Comparison -/

lemma half {x v : ℝ → ℝ} {M : ℝ} (dx : ∀ t ∈ I, HasDerivWithinAt x (v t) I t)
    (bd : ∀ t ∈ I, |v t| ≤ M) (t : ℝ) (ht : t ∈ I) : |x t| ≤ |x 0| + M/2 := by
  have j := Icc_subset_Icc (le_refl (0:ℝ)) ht.2
  have a := prefixIntegral ht.1 (fun s hs => (dx s (j hs)).mono j)
    (fun s _ => (hasDerivAt_id' s).mul_const M) (by simpa using fun s hs => bd s (j hs))
  linarith [mul_le_mul_of_nonneg_right ht.2 ((abs_nonneg _).trans (bd t ht))]

lemma compare {x v a : ℝ → ℝ} {M : ℝ}
    (dx : ∀ t ∈ I, HasDerivWithinAt x (v t) I t)
    (dv : ∀ t ∈ I, HasDerivWithinAt v (a t) I t) (rest : v 0 = 0)
    (bd : ∀ t ∈ I, |a t| ≤ |x t| + M) (t : ℝ) (ht : t ∈ I) :
    3*|x t| ≤ 4*|x 0| + M := by
  obtain ⟨s,hs,f⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ τ))
    (ContinuousOn.abs (show ContinuousOn x I from fun u hu => (dx u hu).continuousWithinAt))
  have top (u : ℝ) (hu : u ∈ I) : |x u| ≤ |x s| := f hu
  have y := half dx (half dv (fun u hu => (bd u hu).trans (add_le_add (top u hu) (le_refl M)))) s hs
  rw [rest,abs_zero] at y
  linarith [top t ht]

variable {b v : ℝ → ℝ} {p h : ℝ} (y : Shift p b v) (hp : 0 ≤ p)

lemma force_zero {t : ℝ} (ht : t ∈ I) : force t 0 = 0 := by
  have e : (∫ i in (0:ℝ)..2, min 0 (base t i)) = ∫ _ in (0:ℝ)..2, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le two_pos.le]
    exact fun i hi => min_eq_left
      ((div_nonneg (pow_nonneg hi.1 3) (by norm_num : (0:ℝ) ≤ 8)).trans (base_lower ht hi.1))
  simp [force,e]

private lemma force_bd {t : ℝ} (ht : t ∈ I) (z : ℝ) : |force t z| ≤ |z| := by
  simpa [force_zero ht] using lip t z 0

include y hp

lemma Shift.bounds (t : ℝ) (ht : t ∈ I) : p/2 ≤ b t ∧ b t ≤ 2*p := by
  have a (s : ℝ) (hs : s ∈ I) : |b s| ≤ 2*p := by
    have z := compare y.motion y.accel y.rest
      (M := 0) (fun u hu => by simpa using force_bd hu (b u)) s hs
    rw [y.start,abs_of_nonneg hp] at z
    linarith
  have z := half (fun u hu => (y.motion u hu).sub_const p)
    (half y.accel (fun u hu => (force_bd hu _).trans (a u hu))) t ht
  simp only [y.start,y.rest,sub_self,abs_zero] at z
  exact ⟨by linarith [(abs_le.mp z).1],(le_abs_self _).trans (a t ht)⟩

lemma Shift.mono : MonotoneOn b I := by
  apply increasing y.motion
  have m := increasing y.accel (by
    intro t ht
    apply div_nonneg _ two_pos.le
    apply intervalIntegral.integral_nonneg two_pos.le
    intro i hi
    exact le_min (by linarith [(y.bounds hp t ht).1])
      ((div_nonneg (pow_nonneg hi.1 3) (by norm_num : (0:ℝ) ≤ 8)).trans (base_lower ht hi.1)))
  exact fun t ht => y.rest.ge.trans (m (left_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ τ)) ht ht.1)

private lemma deficit (hh : h ∈ Ioc (0:ℝ) 1) (scale : p = h^3/16) (t : ℝ) (ht : t ∈ I) :
    |force t (b t)-b t| ≤ h*p := by
  let f (i : ℝ) := min (b t) (base t i)
  have c : Continuous f := by unfold f base; fun_prop
  have hz := hh.1.le
  have hu := hh.2.trans (by norm_num : (1:ℝ) ≤ 2)
  have eq : (∫ i in h..2, f i) = ∫ _ in h..2, b t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hu]
    intro i hi
    exact min_eq_left (by
      linarith [base_lower ht (hz.trans hi.1),
        pow_le_pow_left₀ hz hi.1 3,(y.bounds hp t ht).2])
  have a := mean (c.fun_sub (continuous_const (y := b t))) hz (M := 2*p) (by
    intro i hi
    have w := (div_nonneg (pow_nonneg hi.1 3) (by norm_num : (0:ℝ) ≤ 8)).trans
      (base_lower ht hi.1)
    unfold f
    have e := y.bounds hp t ht
    rw [min_def]
    split <;> exact abs_le.mpr ⟨by linarith,by linarith⟩)
  rw [intervalIntegral.integral_sub (c.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul] at a
  change |(∫ i in (0:ℝ)..2, f i)/2-b t| ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 h)
    (c.intervalIntegrable h 2),eq,intervalIntegral.integral_const,smul_eq_mul]
  exact abs_le.mpr ⟨by linarith [abs_le.mp a],by linarith [abs_le.mp a]⟩

/-- The relative error tends to zero at least linearly in the label scale. -/
lemma Shift.near (hh : h ∈ Ioc (0:ℝ) 1) (scale : p = h^3/16) :
    p*cosh τ-h*p ≤ b τ := by
  have z := compare (fun t ht => (y.motion t ht).fun_sub
    (envelopes one_pos p 0 t).1.hasDerivWithinAt)
    (fun t ht => (y.accel t ht).fun_sub (envelopes one_pos p 0 t).2.hasDerivWithinAt)
    (by simp [y.rest,rate]) (M := h*p) (by
      intro t ht
      rw [one_pow,one_mul]
      linarith [abs_sub_le (force t (b t)) (b t) (radius 1 p 0 t),deficit y hp hh scale t ht])
    τ (right_mem_Icc.mpr (by norm_num))
  simp [radius,y.start] at z
  linarith [(abs_le.mp (show |b τ-p*cosh τ| ≤ h*p by
    linarith [mul_nonneg hh.1.le hp])).1]

end TwoStream.Charge.Moving
