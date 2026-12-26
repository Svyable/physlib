/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.OrderedCharge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability of ordered planar charge sheets
An exact hyperbolic comparison propagates position and velocity errors.

## i. Overview

For a fixed set of labels in [0,M], the planar Gauss force at label i is
i plus an electrode offset. In the fixed voltage model this offset is the
common drive plus the first position moment divided by gap length d.
For voltage integral U the drive is U/d - M. We take this Lagrangian
force law as input. The comparison applies while this law holds, before
loss of labels or crossings. No derivative with respect to charge is used.

## ii. Key results

* `Sheet.stability` bounds the displacement of each label.
* `Sheet.turn` transfers initial errors to a cold field zero at observation.

## iii. Table of contents

- A. Scalar comparison
- B. Sheet force
- C. Stability
- D. Observation

## iv. References

OrderedCharge supplies the comparison of cumulative charges and the inverse field bound.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Charge
open Set Real MeasureTheory

/-! ## A. Scalar comparison -/

/-- Position envelope for initial errors p and v at frequency r. -/
def radius (r p v t : ℝ) := p * cosh (r*t) + v/r * sinh (r*t)

/-- Velocity envelope for the same initial errors. -/
def rate (r p v t : ℝ) := p*r * sinh (r*t) + v * cosh (r*t)

variable {r p v t T M d : ℝ}

private lemma hyper (r t : ℝ) :
    HasDerivAt (fun s => cosh (r*s)) (r*sinh (r*t)) t ∧
    HasDerivAt (fun s => sinh (r*s)) (r*cosh (r*t)) t := by
  have h := (hasDerivAt_id' t).const_mul r
  simp only [mul_one] at h
  constructor
  · simp only [cosh_eq, sinh_eq]
    convert ((h.exp.fun_add h.fun_neg.exp).div_const 2) using 1
    ring
  · simp only [cosh_eq, sinh_eq]
    convert ((h.exp.fun_sub h.fun_neg.exp).div_const 2) using 1
    ring

lemma envelopes (hr : 0 < r) (p v t : ℝ) :
    HasDerivAt (radius r p v) (rate r p v t) t ∧
    HasDerivAt (rate r p v) (r^2 * radius r p v t) t := by
  obtain ⟨a,b⟩ := hyper r t
  unfold rate radius
  constructor
  · convert (a.const_mul p).fun_add (b.const_mul (v/r)) using 1
    field_simp
  · convert (b.const_mul (p*r)).fun_add (a.const_mul v) using 1
    field_simp

private lemma scalarGrowth {f g : ℝ → ℝ}
    (ht : 0 ≤ t) (df : ∀ u ∈ Icc 0 t, HasDerivAt f (g u) u)
    (bound : ∀ u ∈ Icc 0 t, 0 ≤ g u) : f 0 ≤ f t := by
  rcases ht.eq_or_lt with e | l
  · subst t; exact le_rfl
  obtain ⟨u,hu,h⟩ := exists_hasDerivAt_eq_slope f g l
    (fun z hz => (df z hz).continuousAt.continuousWithinAt)
    (fun z hz => df z (Ioo_subset_Icc_self hz))
  have q := bound u (Ioo_subset_Icc_self hu)
  rw [h, le_div_iff₀ (sub_pos.mpr l)] at q
  linarith

/-- Derivative domination preserves the initial slack on both sides. -/
private lemma integrate {f g a b : ℝ → ℝ} (ht : 0 ≤ t)
    (df : ∀ u ∈ Icc 0 t, HasDerivAt f (a u) u)
    (dg : ∀ u ∈ Icc 0 t, HasDerivAt g (b u) u)
    (hb : ∀ u ∈ Icc 0 t, |a u| ≤ b u) :
    |f t| ≤ g t - g 0 + |f 0| := by
  have l := scalarGrowth (g := fun z => b z + a z) ht
    (fun z hz => (dg z hz).fun_add (df z hz))
    (fun z hz => by linarith [(abs_le.mp (hb z hz)).1])
  have h := scalarGrowth (g := fun z => b z - a z) ht
    (fun z hz => (dg z hz).fun_sub (df z hz))
    (fun z hz => by linarith [(abs_le.mp (hb z hz)).2])
  exact abs_le.mpr ⟨by linarith [neg_le_abs (f 0)], by linarith [le_abs_self (f 0)]⟩

/-! ## B. Sheet force -/

/-- The fixed voltage force in charge coordinates, in normalized units. -/
def force (M d : ℝ) (drive : ℝ → ℝ) (X : ℝ → ℝ → ℝ) (t i : ℝ) :=
  i + drive t + (∫ j in (0:ℝ)..M, X t j) / d

/-- A trajectory with its velocity, on a fixed charge interval. -/
structure Sheet (M d T : ℝ) (drive : ℝ → ℝ) (X V : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (fun z : ℝ × ℝ => X z.1 z.2) (Icc 0 T ×ˢ Icc 0 M)
  motion : ∀ i ∈ Icc 0 M, ∀ t ∈ Icc 0 T, HasDerivAt (fun u => X u i) (V t i) t
  newton : ∀ i ∈ Icc 0 M, ∀ t ∈ Icc 0 T,
    HasDerivAt (fun u => V u i) (force M d drive X t i) t

variable {drive : ℝ → ℝ} {X V Y W : ℝ → ℝ → ℝ}

lemma Sheet.force_bound (f : Sheet M d T drive X V) (g : Sheet M d T drive Y W)
    (hd : 0 < d) (hm : 0 ≤ M) (ht : t ∈ Icc 0 T)
    (bound : ∀ i ∈ Icc 0 M, |X t i - Y t i| ≤ p) (i : ℝ) :
    |force M d drive X t i - force M d drive Y t i| ≤ M/d * p := by
  have ix : IntervalIntegrable (X t) volume 0 M :=
    ContinuousOn.intervalIntegrable_of_Icc hm (f.cont.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ h => ⟨ht,h⟩))
  have iy : IntervalIntegrable (Y t) volume 0 M :=
    ContinuousOn.intervalIntegrable_of_Icc hm (g.cont.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ h => ⟨ht,h⟩))
  unfold force
  rw [add_sub_add_left_eq_sub, ← sub_div, ← intervalIntegral.integral_sub ix iy,
    abs_div, abs_of_pos hd, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hd.le
  refine (intervalIntegral.abs_integral_le_integral_abs hm).trans ?_
  simpa only [sub_zero] using Kinetic.integralBound hm (ix.sub iy) bound

/-! ## C. Stability -/

variable (f : Sheet M d T drive X V) (g : Sheet M d T drive Y W)
    (hd : 0 < d) (hm : 0 ≤ M) (hr : 0 < r) (freq : r^2 = M/d)
    (pos : ∀ i ∈ Icc 0 M, |X 0 i - Y 0 i| ≤ p)
    (vel : ∀ i ∈ Icc 0 M, |V 0 i - W 0 i| ≤ v)
include f g hd hm hr freq pos vel

/- A trial envelope controls velocity even if its initial position budget is inflated. -/
omit pos in
private lemma Sheet.velocity {P : ℝ} (trial : ∀ u ∈ Icc 0 T, ∀ j ∈ Icc 0 M,
    |X u j - Y u j| ≤ radius r P v u) (ht : t ∈ Icc 0 T) {i : ℝ} (hi : i ∈ Icc 0 M) :
    |V t i - W t i| ≤ rate r P v t := by
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have h := integrate (f := fun u => V u i - W u i) (g := rate r P v) ht.1
    (fun u hu => (f.newton i hi u (sub hu)).fun_sub (g.newton i hi u (sub hu)))
    (fun u _ => (envelopes hr P v u).2)
    (fun u hu => by rw [freq]; exact f.force_bound g hd hm (sub hu) (trial u (sub hu)) i)
  have e : rate r P v 0 = v := by simp [rate]
  rw [e] at h
  linarith [vel i hi]

private lemma improve {P : ℝ} (trial : ∀ u ∈ Icc 0 T, ∀ j ∈ Icc 0 M,
    |X u j - Y u j| ≤ radius r P v u) (ht : t ∈ Icc 0 T) {i : ℝ} (hi : i ∈ Icc 0 M) :
    |X t i - Y t i| ≤ radius r P v t - P + p := by
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have h := integrate (f := fun u => X u i - Y u i) (g := radius r P v) ht.1
    (fun u hu => (f.motion i hi u (sub hu)).fun_sub (g.motion i hi u (sub hu)))
    (fun u _ => (envelopes hr P v u).1)
    (fun u hu => f.velocity g hd hm hr freq vel trial (sub hu) hi)
  have e : radius r P v 0 = P := by simp [radius]
  rw [e] at h
  linarith [pos i hi]

/-- The maximal excess divided by cosh is absorbed by the initial position slack. -/
lemma Sheet.stability (ht : t ∈ Icc 0 T) {i : ℝ} (hi : i ∈ Icc 0 M) :
    |X t i - Y t i| ≤ radius r p v t := by
  let K := Icc (0:ℝ) T ×ˢ Icc (0:ℝ) M
  let err := fun z : ℝ × ℝ => (|X z.1 z.2 - Y z.1 z.2| - radius r p v z.1) / cosh (r*z.1)
  have cr : Continuous (radius r p v) :=
    continuous_iff_continuousAt.mpr fun u => (envelopes hr p v u).1.continuousAt
  have ce : ContinuousOn err K :=
    ((f.cont.sub g.cont).abs.sub (cr.comp continuous_fst).continuousOn).div
      (continuous_cosh.comp (continuous_const.mul continuous_fst)).continuousOn
      (fun z _ => (cosh_pos _).ne')
  obtain ⟨z,hz,hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    (show K.Nonempty from ⟨(t,i),ht,hi⟩) ce
  let P := p + err z
  have trial (s : ℝ) (hs : s ∈ Icc 0 T) (j : ℝ) (hj : j ∈ Icc 0 M) :
      |X s j - Y s j| ≤ radius r P v s := by
    have e : err (s,j) ≤ err z := hmax (show (s,j) ∈ K from ⟨hs,hj⟩)
    have l := (div_le_iff₀ (cosh_pos (r*s))).mp e
    change |X s j - Y s j| - radius r p v s ≤ err z * cosh (r*s) at l
    unfold P radius
    unfold radius at l
    linarith
  have eq : radius r P v z.1 = |X z.1 z.2 - Y z.1 z.2| := by
    have l := div_mul_cancel₀ (|X z.1 z.2 - Y z.1 z.2| - radius r p v z.1)
      (cosh_pos (r*z.1)).ne'
    unfold P err radius
    unfold radius at l
    linarith
  have e := improve f g hd hm hr freq pos vel trial hz.1 hz.2
  rw [eq] at e
  have le : P ≤ p := by linarith
  exact (trial t ht i hi).trans (add_le_add_left
    (mul_le_mul_of_nonneg_right le (cosh_pos _).le) _)

/-- Velocity stability for every label with the same initial budgets. -/
lemma Sheet.velocity_bound (ht : t ∈ Icc 0 T) {i : ℝ} (hi : i ∈ Icc 0 M) :
    |V t i - W t i| ≤ rate r p v t :=
  f.velocity g hd hm hr freq vel
    (fun _ hu _ hj => f.stability g hd hm hr freq pos vel hu hj) ht hi

omit pos vel in
/-- With matching data, positions and velocities agree throughout the time interval. -/
lemma Sheet.unique (hx : ∀ i ∈ Icc 0 M, X 0 i = Y 0 i)
    (hv : ∀ i ∈ Icc 0 M, V 0 i = W 0 i) (ht : t ∈ Icc 0 T) {i : ℝ} (hi : i ∈ Icc 0 M) :
    X t i = Y t i ∧ V t i = W t i := by
  have a : ∀ j ∈ Icc 0 M, |X 0 j - Y 0 j| ≤ 0 := fun j hj => by simp [hx j hj]
  have b : ∀ j ∈ Icc 0 M, |V 0 j - W 0 j| ≤ 0 := fun j hj => by simp [hv j hj]
  constructor
  · simpa [radius, sub_eq_zero] using f.stability g hd hm hr freq a b ht hi
  · simpa [rate, sub_eq_zero] using f.velocity_bound g hd hm hr freq a b ht hi

omit g pos vel hd in
/-- A uniform translation by the envelope solves the same sheet law. This
realizes both error profiles as signed differences for any starting sheet.
A translated sheet may cease to fit between physical electrodes. -/
lemma Sheet.translate (p v : ℝ) :
    Sheet M d T drive (fun u i => X u i + radius r p v u)
      (fun u i => V u i + rate r p v u) where
  cont := by
    have cr : Continuous (radius r p v) :=
      continuous_iff_continuousAt.mpr fun u => (envelopes hr p v u).1.continuousAt
    exact f.cont.add (cr.comp continuous_fst).continuousOn
  motion i hi u hu := (f.motion i hi u hu).fun_add (envelopes hr p v u).1
  newton i hi u hu := by
    have ix : IntervalIntegrable (X u) volume 0 M :=
      ContinuousOn.intervalIntegrable_of_Icc hm (f.cont.comp
        (continuous_const.prodMk continuous_id).continuousOn (fun _ h => ⟨hu,h⟩))
    convert (f.newton i hi u hu).fun_add (envelopes hr p v u).2 using 1
    unfold force
    rw [intervalIntegral.integral_add ix intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, freq]
    ring

/-! ## D. Observation -/

open VirtualCathode

/-- Initial errors give cubic displacement via the reference mass in windows
of exactly the propagated position radius. Only the observation needs rank maps. -/
lemma Sheet.turn (ht : t ∈ Icc 0 T) {s : Shape} {k b w : ℝ}
    {F G H E x a y c : ℝ → ℝ} (obs : Ranked M F (X t)) (base : Ranked M G (Y t))
    (pair : VoltagePair F G H E d) (ref : Reference s k d x a y c E)
    (mass : ∀ z, G (z + radius r p v t) - G z ≤ b)
    (hw : w ∈ Icc 0 d) (zero : H w = 0) :
    6*k^4*|w - x s.l| ≤ (2*b)^3 :=
  obs.turn base pair ref
    (fun _ h l => f.stability g hd hm hr freq pos vel ht ⟨h.le,l⟩) mass hw zero

end TwoStream.Charge
