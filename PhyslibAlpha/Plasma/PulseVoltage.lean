/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.ColdPulse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Common voltage and initial currents for the cold pulse
The signed voltage is fixed even as the interior field zero moves.

## i. Overview

A compact primitive of the velocity pulse makes the voltage independent
of amplitude. The proof integrates in charge coordinates without taking a
derivative of the inverse field at the singularity. Initial current is the
continuous extension of charge density times particle speed.

## ii. Key results

* `voltage` proves equality of the electrode potentials at every time.
* `currentBound` controls the initial interval current error.

## iii. Table of contents

- A. Compact primitive
- B. Voltage
- C. Initial data

## iv. References

ColdPulse defines the particle motion and the inverse field.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Pulse
open Set

/-! ## A. Compact primitive -/

/-- A primitive vanishing on both sides of the pulse. -/
def W (a : ℝ) := cut (9-a^2) * ((9-a^2)^2/8 - 3/2*(9-a^2))

lemma dw (a : ℝ) : HasDerivAt W (bump a) a := by
  have g := ((hasDerivAt_id' a).pow 2).const_sub 9
  unfold W
  convert! ((dc (9-a^2)).comp a g).fun_mul
    (((g.pow 2).div_const 8).fun_sub (g.const_mul (3/2))) using 1
  simp only [Nat.cast_ofNat,Function.comp_apply,Pi.pow_apply,bump,cut]
  rcases le_total 0 (9-a^2) with l | l
  · rw [max_eq_left l]
    ring
  · rw [max_eq_right l]
    ring

lemma vanish {a : ℝ} (h : 9 ≤ a^2) : W a = 0 := by
  simp [W,cut,max_eq_right (sub_nonpos.mpr h)]

/-- Primitive of the position in charge coordinates. -/
def area (δ t z : ℝ) := 64/3*z + z^4/12 + δ*t*W (z-t)

lemma da (δ t z : ℝ) : HasDerivAt (area δ t) (X δ t z) z := by
  have u := hasDerivAt_id' z
  unfold area X
  convert! (((u.const_mul (64/3)).fun_add ((u.pow 4).div_const 12)).fun_add
    (((dw (z-t)).comp z (u.sub_const t)).const_mul (δ*t))) using 1
  simp only [Nat.cast_ofNat]
  ring

/-! ## B. Voltage -/

variable {δ t : ℝ}

lemma edges (δ : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    X δ t (-4) = 0 ∧ X δ t 4 = 128/3 ∧
    speed δ (-4-t) t = 16 ∧ speed δ (4-t) t = 16 := by
  have l : 9 ≤ (-4-t)^2 := by nlinarith [ht.1]
  have r : 9 ≤ (4-t)^2 := by nlinarith [ht.2]
  simp only [X,speed,off l,off r]
  constructor
  · ring
  refine ⟨?_,?_,?_⟩ <;> ring

lemma voltage (h : small δ) (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ x in (0:ℝ)..128/3, E δ t x) = 0 := by
  let F := fun x => ∫ u in (0:ℝ)..x, E δ t u
  have c := fieldContinuous h ht
  have df (x : ℝ) : HasDerivAt F (E δ t x) x :=
    intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 x)
      c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  let G := fun z => F (X δ t z) - 2*z*X δ t z + 2*area δ t z
  have dg (z : ℝ) : HasDerivAt G 0 z := by
    have u := dx δ t z
    unfold G
    convert! (((df (X δ t z)).comp z u).fun_sub
      (((hasDerivAt_id' z).const_mul 2).fun_mul u)).fun_add
        ((da δ t z).const_mul 2) using 1
    rw [gauss h ht]
    ring
  obtain ⟨z,_,e⟩ := exists_hasDerivAt_eq_slope G (fun _ => 0)
    (show (-4:ℝ) < 4 by norm_num) (fun z _ => (dg z).continuousAt.continuousWithinAt)
    (fun z _ => dg z)
  have l := vanish (a := -4-t) (by nlinarith [ht.1])
  have r := vanish (a := 4-t) (by nlinarith [ht.2])
  simp only [G,area,(edges δ ht).1,(edges δ ht).2.1,l,r,F,
    intervalIntegral.integral_same] at e
  linarith

/-! ## C. Initial data -/

lemma initial (δ : ℝ) (x : ℝ) : E δ 0 x = E 0 0 x := by
  have z : X δ 0 = X 0 0 := by funext a; simp [X]
  rw [E,E,z]

/-- Current as a function of the initial charge label. -/
def J (δ a : ℝ) := 2 + 2*δ*a*cut (9-a^2)

lemma initialJacobian (δ a : ℝ) : HasDerivAt (X δ 0) (a^2) a := by
  simpa only [mul_zero,zero_mul,add_zero] using dx δ 0 a

lemma currentLaw (δ a : ℝ) : J δ a * a^2 = 2 * speed δ a 0 := by
  unfold J speed bump
  ring

lemma currentContinuous (δ : ℝ) : Continuous (J δ) := by
  have c : Continuous cut := continuous_iff_continuousAt.mpr fun x => (dc x).continuousAt
  exact continuous_const.add ((continuous_const.mul continuous_id').mul
    (c.comp (continuous_const.sub (continuous_id'.pow 2))))

lemma error (h : small δ) (a : ℝ) : |J δ a - J 0 a| ≤ 486*δ := by
  simp only [J,mul_zero,zero_mul,add_zero,add_sub_cancel_left]
  have p := h.1
  by_cases l : 9 ≤ a^2
  · rw [cut,max_eq_right (sub_nonpos.mpr l)]
    simpa using (show 0 ≤ 486*δ by positivity)
  have m : |a| ≤ 3 := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  have v : cut (9-a^2) ≤ 81 := by
    rw [cut,max_eq_left (sub_nonneg.mpr (le_of_not_ge l))]
    nlinarith [sq_nonneg a]
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ 2*δ by positivity),
    abs_of_nonneg (show 0 ≤ cut (9-a^2) from sq_nonneg _)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ 2*δ)) v
    (sq_nonneg _) (by positivity)).trans_eq (by ring)

lemma currentBound (h : small δ) (a b : ℝ) :
    |(J δ a - J 0 a) - (J δ b - J 0 b)| ≤ 972*δ := by
  exact (abs_sub _ _).trans ((add_le_add (error h a) (error h b)).trans_eq (by ring))

end TwoStream.Pulse
