/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Bondi.Memory

/-!
# Recovering axisymmetric memory from angular flux

The two pole conditions at the far end of the sky are exactly two moment constraints.

## i. Overview

Use x equal to the cosine of colatitude. For axisymmetric electric shear change
C in an orthonormal polar frame, write H(x) = (1 - x²) C(x). Its double
divergence is H'' in this reduction. The source is the sum of the integrated
squared news and four times the mass-aspect change. We solve the reduced scalar
equation with H and H' zero at both poles. No boundary condition is dropped.

## ii. Key results

- `pole_compatibility` tests the monopole and dipole of the source.
- `angular_reconstruction` recovers the weighted shear at every angle.
- `regular_memory_iff` gives necessary and sufficient conditions for existence.

## iii. Table of contents

- A. Angular equation
- B. Compatibility and inversion

## iv. References

* Direct consequence of the vacuum constraint in `Bondi.Memory`.
-/

@[expose] public section

namespace GeneralRelativity.Bondi

open Set

/-!
## A. Angular equation
-/

/-- The reduced angular equation with the two southern pole conditions. -/
structure SouthSolution (F H V : ℝ → ℝ) : Prop where
  /-- Derivative of weighted shear. -/
  first : ∀ x ∈ Icc (-1) 1, HasDerivAt H (V x) x
  /-- The double divergence equals the memory source. -/
  second : ∀ x ∈ Icc (-1) 1, HasDerivAt V (F x) x
  /-- Weighted shear vanishes at the starting pole. -/
  value : H (-1) = 0
  /-- No linear term at the pole. -/
  slope : V (-1) = 0

/-- Regularity at both ends of the reduced angular equation. -/
def RegularMemory (F H : ℝ → ℝ) : Prop :=
  ∃ V, SouthSolution F H V ∧ H 1 = 0 ∧ V 1 = 0

/-- Vanishing monopole and dipole, using unnormalized angular moments. -/
def CompatibleSource (F : ℝ → ℝ) : Prop :=
  (∫ x in (-1 : ℝ)..1, F x) = 0 ∧ (∫ x in (-1 : ℝ)..1, x * F x) = 0

variable {F H V : ℝ → ℝ}

private lemma south_integral (h : SouthSolution F H V) (hc : Continuous F)
    {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    (∫ t in (-1 : ℝ)..x, (x - t) * F t) = H x := by
  have hd (t : ℝ) (ht : t ∈ uIcc (-1) x) :
      HasDerivAt (fun u => H u + (x - u) * V u) ((x - t) * F t) t := by
    rw [uIcc_of_le hx.1] at ht
    have hu : t ∈ Icc (-1) 1 := ⟨ht.1, ht.2.trans hx.2⟩
    convert (h.first t hu).add (((hasDerivAt_id' t).const_sub x).mul (h.second t hu)) using 1
    ring
  have hw : Continuous (fun t => (x - t) * F t) := (continuous_const.sub continuous_id).mul hc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hw.intervalIntegrable _ _)]
  simp [h.value, h.slope]

/-!
## B. Compatibility and inversion
-/

/-- The two remaining boundary values vanish exactly for a compatible source. -/
lemma pole_compatibility (h : SouthSolution F H V) (hc : Continuous F) :
    H 1 = 0 ∧ V 1 = 0 ↔ CompatibleSource F := by
  have he : (∫ t in (-1 : ℝ)..1, F t) = V 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := V) _ (hc.intervalIntegrable _ _),
      h.slope, sub_zero]
    intro t ht
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    exact h.second t ht
  have hw := south_integral h hc (show (1 : ℝ) ∈ Icc (-1) 1 by norm_num)
  simp only [sub_mul, one_mul] at hw
  have ht : Continuous (fun t => t * F t) := continuous_id.mul hc
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
    (ht.intervalIntegrable _ _), he] at hw
  unfold CompatibleSource
  rw [he]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- Inversion uses a triangular kernel. -/
lemma angular_reconstruction (h : RegularMemory F H) (hc : Continuous F)
    {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    H x = ∫ t in (-1 : ℝ)..x, (x - t) * F t := by
  obtain ⟨_, hs, _⟩ := h
  exact (south_integral hs hc hx).symm

/-- The monopole and dipole constraints are sufficient as well as necessary. -/
lemma regular_memory_iff (hc : Continuous F) :
    (∃ H, RegularMemory F H) ↔ CompatibleSource F := by
  constructor
  · rintro ⟨H, V, hs, hv⟩
    exact (pole_compatibility hs hc).mp hv
  · intro hm
    let V := fun x => ∫ t in (-1 : ℝ)..x, F t
    let H := fun x => ∫ t in (-1 : ℝ)..x, V t
    have hs (x : ℝ) : HasDerivAt V (F x) x :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
        hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    have hv : Continuous V := continuous_iff_continuousAt.mpr fun x => (hs x).continuousAt
    have ha : SouthSolution F H V :=
      ⟨fun x _ => intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable _ _)
        hv.aestronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt,
        fun x _ => hs x, by simp [H], by simp [V]⟩
    exact ⟨H, V, ha, (pole_compatibility ha hc).mpr hm⟩

end GeneralRelativity.Bondi
