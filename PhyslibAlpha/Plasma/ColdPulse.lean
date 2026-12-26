/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.CurrentObstruction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# An ordered pulse through a cold turning point
A compact velocity perturbation preserves charge order through a singular focus.

## i. Overview

The coordinate z is half the field. Each particle has z = a + t, with
charge two per unit label a. A small positive pulse changes its initial
velocity without changing the acceleration. Order is proved globally
for times from zero to one, including the degenerate initial Jacobian.

## ii. Key results

* `ordered` excludes crossings.
* `motion` verifies Newton acceleration in the inverse charge field.

## iii. Table of contents

- A. Cutoff
- B. Ordered maps
- C. Particle equations

## iv. References

See OrderedExpansion for the charge coordinate convention.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Pulse
open Set Filter Topology

/-! ## A. Cutoff -/

/-- Squared positive part. -/
def cut (x : ℝ) := max x 0 ^ 2

lemma dc (x : ℝ) : HasDerivAt cut (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with l | e | l
  · rw [max_eq_right l.le,mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds l] with y hy
    simp [cut,max_eq_right (le_of_lt hy)]
  · subst x
    simp only [max_self,mul_zero]
    have a : HasDerivWithinAt cut 0 (Iic 0) 0 := by
      apply (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr
      · intro y hy
        simp [cut,max_eq_right (show y ≤ 0 from hy)]
      · simp [cut]
    have b : HasDerivWithinAt cut 0 (Ici 0) 0 := by
      have z : HasDerivAt (fun y : ℝ => y^2) 0 0 := by
        simpa using! (hasDerivAt_id' (0:ℝ)).pow 2
      apply z.hasDerivWithinAt.congr
      · intro y hy
        simp [cut,max_eq_left (show 0 ≤ y from hy)]
      · simp [cut]
    simpa using (a.union b)
  · rw [max_eq_left l.le]
    have z : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
      simpa using! (hasDerivAt_id' x).pow 2
    apply z.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds l] with y hy
    simp [cut,max_eq_left (le_of_lt hy)]

/-- Compact odd velocity pulse. -/
def bump (a : ℝ) := a^3 * cut (9-a^2)

/-- Derivative of the velocity pulse. -/
def slope (a : ℝ) := 3*a^2 * cut (9-a^2) - 4*a^4 * max (9-a^2) 0

lemma db (a : ℝ) : HasDerivAt bump (slope a) a := by
  unfold bump slope
  have h := (hasDerivAt_id' a).pow 2
  convert! ((hasDerivAt_id' a).pow 3).fun_mul
    ((dc (9-a^2)).comp a (h.const_sub 9)) using 1
  simp only [Nat.cast_ofNat,Function.comp_apply,Pi.pow_apply]
  ring

lemma off {a : ℝ} (h : 9 ≤ a^2) : bump a = 0 := by
  simp [bump,cut,max_eq_right (sub_nonpos.mpr h)]

/-! ## B. Ordered maps -/

/-- Position at a specified half field. -/
def X (δ t z : ℝ) := 64/3 + z^3/3 + δ*t*bump (z-t)

lemma dx (δ t z : ℝ) : HasDerivAt (X δ t) (z^2 + δ*t*slope (z-t)) z := by
  unfold X
  convert! ((((hasDerivAt_id' z).pow 3).div_const 3).const_add (64/3)).fun_add
    (((db (z-t)).comp z ((hasDerivAt_id' z).sub_const t)).const_mul (δ*t)) using 1
  simp only [Nat.cast_ofNat]
  ring

variable {δ t : ℝ}

/-- A conservative amplitude range suffices. -/
def small (δ : ℝ) := δ ∈ Icc (0:ℝ) (1/100000)

lemma lower (h : small δ) (ht : t ∈ Icc (0:ℝ) 1) (a : ℝ) :
    -(a+t)^2/2 ≤ δ*t*slope a := by
  have d := mul_nonneg h.1 ht.1
  have u : δ*t ≤ 1/100000 := (mul_le_of_le_one_right h.1 ht.2).trans h.2
  by_cases l : 9 ≤ a^2
  · simp only [slope,cut,max_eq_right (sub_nonpos.mpr l)]
    nlinarith [sq_nonneg (a+t)]
  rw [slope,cut,max_eq_left (sub_nonneg.mpr (le_of_not_ge l))]
  by_cases m : a^2 ≤ 9/4
  · have z := mul_nonneg (mul_nonneg (sq_nonneg a) (sub_nonneg.mpr (le_of_not_ge l)))
      (show 0 ≤ 27-7*a^2 by linarith)
    nlinarith [mul_nonneg d z,sq_nonneg (a+t)]
  have v : 1/4 ≤ (a+t)^2 := by
    have k : a ≤ -(3/2) ∨ 3/2 ≤ a := by
      by_contra! w
      nlinarith [mul_pos (sub_pos.mpr w.1) (sub_pos.mpr w.2)]
    rcases k with k | k
    · nlinarith [ht.2]
    · nlinarith [ht.1]
  have z : 4*a^4*(9-a^2) ≤ 2916 := by
    have q : a^4 ≤ 81 := by nlinarith [sq_nonneg a]
    nlinarith [mul_nonneg (show 0 ≤ 4*a^4 by positivity) (sq_nonneg a)]
  have w := mul_nonneg d (show 0 ≤ 3*a^2*(9-a^2)^2 by positivity)
  linarith [mul_le_mul_of_nonneg_left z d]

lemma ordered (h : small δ) (ht : t ∈ Icc (0:ℝ) 1) : StrictMono (X δ t) := by
  intro x y l
  let f := fun z => X δ t z - z^3/6
  have df (z : ℝ) : HasDerivAt f (z^2/2 + δ*t*slope (z-t)) z := by
    convert! (dx δ t z).fun_sub (((hasDerivAt_id' z).pow 3).div_const 6) using 1
    simp only [Nat.cast_ofNat]
    ring
  obtain ⟨z,_,e⟩ := exists_hasDerivAt_eq_slope f _ l
    (fun z _ => (df z).continuousAt.continuousWithinAt) (fun z _ => df z)
  have m := lower h ht (z-t)
  rw [sub_add_cancel] at m
  have p := (le_div_iff₀ (sub_pos.mpr l)).mp
    (show 0 ≤ (f y-f x)/(y-x) by rw [← e]; linarith)
  have k : x^3 < y^3 := (show Odd 3 from ⟨1,rfl⟩).strictMono_pow l
  unfold f at p
  linarith

/-! ## C. Particle equations -/

lemma onto (δ : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Function.Surjective (X δ t) := by
  intro x
  let r := |x| + 100
  have p : 100 ≤ r := by unfold r; linarith [abs_nonneg x]
  have m : 100*r ≤ r^3 := by
    nlinarith [mul_nonneg
      (show 0 ≤ r^2-100 by nlinarith) (show 0 ≤ r by linarith)]
  have c : Continuous (X δ t) :=
    continuous_iff_continuousAt.mpr fun z => (dx δ t z).continuousAt
  have l : X δ t (-r) ≤ x := by
    rw [X,off (show 9 ≤ (-r-t)^2 by nlinarith [ht.1])]
    linarith [show -x ≤ r-100 by unfold r; linarith [neg_le_abs x]]
  have u : x ≤ X δ t r := by
    rw [X,off (show 9 ≤ (r-t)^2 by nlinarith [ht.2])]
    linarith [show x ≤ r-100 by unfold r; linarith [le_abs_self x]]
  obtain ⟨z,_,e⟩ := intermediate_value_Icc (show -r ≤ r by linarith) c.continuousOn
    (show x ∈ Icc _ _ from ⟨l,u⟩)
  exact ⟨z,e⟩

/-- Field obtained by inverting the charge label. -/
def E (δ t x : ℝ) := 2 * Function.invFun (X δ t) x

lemma gauss (h : small δ) (ht : t ∈ Icc (0:ℝ) 1) (z : ℝ) :
    E δ t (X δ t z) = 2*z := by
  rw [E,Function.leftInverse_invFun (ordered h ht).injective z]

lemma fieldContinuous (h : small δ) (ht : t ∈ Icc (0:ℝ) 1) :
    Continuous (E δ t) := by
  let f := (ordered h ht).orderIsoOfSurjective _ (onto δ ht)
  have eq : E δ t = fun x => 2*f.symm x := by
    funext x
    obtain ⟨z,rfl⟩ := onto δ ht x
    rw [gauss h ht]
    exact congrArg (fun u : ℝ => 2*u) (f.symm_apply_apply z).symm
  rw [eq]
  exact continuous_const.mul f.symm.continuous

/-- Trajectory of a particle with initial half field a. -/
def path (δ a t : ℝ) := X δ t (a+t)

/-- Particle velocity. -/
def speed (δ a t : ℝ) := (a+t)^2 + δ*bump a

lemma motion (h : small δ) (ht : t ∈ Icc (0:ℝ) 1) (a : ℝ) :
    HasDerivAt (path δ a) (speed δ a t) t ∧
    HasDerivAt (speed δ a) (E δ t (path δ a t)) t := by
  have w := (hasDerivAt_id' t).const_add a
  constructor
  · unfold path X speed
    simp only [add_sub_cancel_right]
    convert! (((w.pow 3).div_const 3).const_add (64/3)).fun_add
      (((hasDerivAt_id' t).const_mul δ).mul_const (bump a)) using 1
    simp only [Nat.cast_ofNat]
    ring
  · rw [path,gauss h ht]
    unfold speed
    simpa only [Nat.cast_ofNat,Nat.add_one_sub_one,pow_one,mul_one] using!
      ((w.pow 2).add_const (δ*bump a))

end TwoStream.Pulse
