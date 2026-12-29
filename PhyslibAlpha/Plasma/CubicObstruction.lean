/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.PulseVoltage
import Mathlib.Tactic.Positivity

/-!
# Obstruction to cubic tracking from initial charge and current
A small velocity pulse moves the zero linearly in its amplitude.

## i. Overview

The unperturbed solution is a joined cold reference of current two.
The perturbation has the same initial field and electrode data, and
arbitrarily small initial current discrepancy. At time one the zero
moves by exactly 64 times the amplitude. No fixed exponential rate
in the proposed cubic initial error bound covers this family.

## ii. Key results

* `reference` connects the stationary pulse to the joined branch definition.
* `counterexample` violates the estimate at arbitrarily small positive amplitude.

## iii. Table of contents

- A. The joined reference
- B. The moving zero
- C. Failure of uniform cubic control

## iv. References

See ColdPulse for order and Newton's equation and PulseVoltage for boundary data.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Pulse
open Set Real VirtualCathode Filter Topology

/-! ## A. The joined reference -/

/-- Symmetric pure slow stream. -/
def shape : Shape := ⟨1,0,1,4,4,by norm_num,le_rfl,le_rfl,by norm_num,by norm_num⟩

/-- Distance from the focus. -/
def radius (u : ℝ) := u^3/3

/-- Outward field on either branch. -/
def magnitude (u : ℝ) := 2*u

lemma branch (p : Profile) (m : p.m = 0) (r : p.r = 0) :
    Branch p (√2) 4 radius magnitude := by
  have dr (u : ℝ) : HasDerivAt radius (u^2) u := by
    unfold radius
    convert! ((hasDerivAt_id' u).pow 3).div_const 3 using 1
    simp only [Nat.cast_ofNat]
    ring
  have dm (u : ℝ) : HasDerivAt magnitude 2 u := by
    unfold magnitude
    simpa using! (hasDerivAt_id' u).const_mul (2:ℝ)
  refine ⟨by positivity,by norm_num,by simp [radius],
    fun u _ => (dr u).continuousAt.continuousWithinAt,
    fun u _ => (dm u).continuousAt.continuousWithinAt,
    fun u _ => (dr u).differentiableAt,fun u _ => (dm u).differentiableAt,
    fun u hu => mul_pos two_pos hu.1,?_,?_⟩
  · intro u _
    rw [(dr u).deriv,magnitude,Profile.slow,m,zero_add]
  · intro u _
    rw [(dr u).deriv,(dm u).deriv,Profile.slow,m,r,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring

lemma baseline : small 0 := ⟨le_rfl,by norm_num⟩

lemma stationary (t x : ℝ) : E 0 t x = E 0 0 x := by
  have e : X 0 t = X 0 0 := by funext z; simp [X]
  rw [E,E,e]

lemma reference : Charge.Reference shape (√2) (128/3)
    radius magnitude radius magnitude (E 0 0) := by
  have g := gauss baseline (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
  constructor
  · constructor
    · change Branch shape.left (1*√2) 4 radius magnitude
      rw [one_mul]
      exact branch _ rfl (by simp [Shape.left,shape])
    · exact branch shape.right rfl rfl
    · norm_num [magnitude]
    · norm_num [radius,shape]
  · intro u _
    rw [show radius shape.l - radius u = X 0 0 (-u) by
      simp only [radius,shape,X]; ring, g,magnitude]
    ring
  · intro u _
    rw [show radius shape.l + radius u = X 0 0 u by
      simp only [radius,shape,X]; ring, g,magnitude]

/-! ## B. The moving zero -/

variable {δ t : ℝ}

lemma intervalCharge (h : small δ) (ht : t ∈ Icc (0:ℝ) 1) (a b : ℝ) :
    E δ t (path δ b t) - E δ t (path δ a t) = 2*(b-a) := by
  rw [path,path,gauss h ht,gauss h ht]
  ring

lemma uniqueZero (h : small δ) (ht : t ∈ Icc (0:ℝ) 1) (w : ℝ) :
    E δ t w = 0 ↔ w = X δ t 0 := by
  obtain ⟨z,rfl⟩ := onto δ ht w
  rw [gauss h ht,(ordered h ht).injective.eq_iff]
  simp

lemma interiorZero (h : small δ) (ht : t ∈ Icc (0:ℝ) 1) :
    X δ t 0 ∈ Ioo 0 (128/3) := by
  have m := ordered h ht
  exact ⟨(edges δ ht).1.symm.trans_lt (m (show (-4:ℝ) < 0 by norm_num)),
    (m (show (0:ℝ) < 4 by norm_num)).trans_eq (edges δ ht).2.1⟩

lemma shift (h : small δ) :
    |X δ 1 0 - radius shape.l| = 64*δ := by
  rw [show X δ 1 0 - radius shape.l = -(64*δ) by
    norm_num [X,radius,shape,bump,cut,max_def]; ring,abs_neg,
    abs_of_nonneg (mul_nonneg (by norm_num) h.1)]

/-- Spatial current at the initial time, including its continuous trace. -/
def spatial (δ x : ℝ) := J δ (E δ 0 x / 2)

lemma trace (h : small δ) : Continuous (spatial δ) :=
  (currentContinuous δ).comp ((fieldContinuous h
    (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)).div_const 2)

lemma spatialBound (h : small δ) (x y : ℝ) :
    |(spatial δ x - spatial 0 x) - (spatial δ y - spatial 0 y)| ≤ 972*δ := by
  unfold spatial
  rw [initial δ x,initial δ y]
  exact currentBound h _ _

/-- Away from the singular label, spatial Gauss density times velocity
recovers the initial current used in the comparison. -/
lemma physicalCurrent (h : small δ) {a : ℝ} (ha : a ≠ 0) :
    deriv (E δ 0) (X δ 0 a) * speed δ a 0 = spatial δ (X δ 0 a) := by
  have ht : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  let g := Function.invFun (X δ 0)
  have cg : Continuous g := by
    have e : g = fun x => E δ 0 x / 2 := by
      funext x
      unfold E g
      ring
    rw [e]
    exact (fieldContinuous h ht).div_const 2
  have l : g (X δ 0 a) = a := Function.leftInverse_invFun (ordered h ht).injective a
  have dr : HasDerivAt g (a^2)⁻¹ (X δ 0 a) :=
    HasDerivAt.of_local_left_inverse cg.continuousAt
      (by rw [l]; exact initialJacobian δ a) (pow_ne_zero _ ha)
      (Eventually.of_forall (Function.rightInverse_invFun (onto δ ht)))
  have df : HasDerivAt (E δ 0) (2*(a^2)⁻¹) (X δ 0 a) := dr.const_mul 2
  rw [df.deriv,spatial,gauss h ht,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  calc
    _ = (2*speed δ a 0) * (a^2)⁻¹ := by ring
    _ = _ := by rw [← currentLaw,mul_inv_cancel_right₀ (pow_ne_zero _ ha)]

/-- Positive times regularize the moving field zero for positive amplitude. -/
lemma opens (p : 0 < δ) (ht : t ∈ Ioc (0:ℝ) 1) :
    0 < deriv (X δ t) 0 := by
  rw [(dx δ t 0).deriv,zero_pow (by decide : 2 ≠ 0),zero_add,zero_sub]
  have l : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
  have m : 0 < 9-(-t)^2 := by nlinarith
  rw [slope,cut,max_eq_left m.le]
  apply mul_pos (mul_pos p ht.1)
  have z := mul_pos (mul_pos (sq_pos_of_pos ht.1) m)
    (show 0 < 27-7*t^2 by linarith)
  linarith

/-! ## C. Failure of uniform cubic control -/

lemma chooseAmplitude (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, small δ ∧ 0 < δ ∧ δ < η ∧ (972*exp C)^3 * δ^2 < 1536 := by
  have c : Continuous (fun u : ℝ => (972*exp C)^3 * u^2) :=
    continuous_const.mul (continuous_id'.pow 2)
  have e : ∀ᶠ u in 𝓝[>] (0:ℝ), (972*exp C)^3 * u^2 < 1536 :=
    (c.continuousAt.eventually (gt_mem_nhds (by norm_num :
      (972*exp C)^3 * (0:ℝ)^2 < 1536))).filter_mono nhdsWithin_le_nhds
  have f : ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ Ioc (0:ℝ) (1/100000) :=
    Ioc_mem_nhdsGT (by norm_num)
  obtain ⟨u,⟨hu,l⟩,v⟩ := ((f.and (eventually_lt_nhds hη |>.filter_mono
    nhdsWithin_le_nhds)).and e).exists
  exact ⟨u,⟨hu.1.le,hu.2⟩,hu.1,l,v⟩

/-- The charge error is zero and 972δ bounds the current oscillation.
The right hand side is the proposed budget at time one. -/
lemma counterexample (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, small δ ∧ 0 < δ ∧ δ < η ∧
      (∀ x, E δ 0 x = E 0 0 x) ∧
      (∀ a b, |(spatial δ a - spatial 0 a) - (spatial δ b - spatial 0 b)| ≤ 972*δ) ∧
      (∀ t ∈ Icc (0:ℝ) 1, (∫ x in (0:ℝ)..128/3, E δ t x) = 0) ∧
      ∃ w ∈ Ioo 0 (128/3), E δ 1 w = 0 ∧
        (972*δ * exp C)^3 < 6*(√2)^4*|w - radius shape.l| := by
  obtain ⟨u,h,p,l,e⟩ := chooseAmplitude C hη
  have ht : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  refine ⟨u,h,p,l,initial u,spatialBound h,fun _ ht => voltage h ht,
    X u 1 0,interiorZero h ht,(uniqueZero h ht _).mpr rfl,?_⟩
  rw [shift h,show (√2)^4 = (4:ℝ) by
    rw [show 4 = 2*2 by decide,pow_mul,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num]
  linarith [mul_lt_mul_of_pos_right e p]

end TwoStream.Pulse
