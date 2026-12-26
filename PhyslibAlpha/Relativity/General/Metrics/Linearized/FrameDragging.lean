/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Linearized.GravitomagneticTidal
public import PhyslibAlpha.Relativity.General.Metrics.Linearized.VacuumFrame

/-!
# Stationary frame dragging from the spin dipole

Differentiate the exterior shift to recover the Lense–Thirring precession vector.

## i. Overview

The shift convention is twice the cross product of spin and position divided by
the cube of the radius. Spin includes the overall coupling in geometric units.
We use half the spatial curl as the stationary precession observable. The metric
bridge requires the prescribed shift locally and stationarity of the spatial block.

## ii. Key results

- `lenseThirring_curl` computes the precession off the source.
- `lenseThirring_tide` identifies its spatial gradient with magnetic curvature.

## iii. Table of contents

- A. Radial derivatives
- B. Dipole curl
- C. Stationary curvature

## iv. References

* Direct derivation using the component conventions in the imported modules.
-/

@[expose] public section

namespace GeneralRelativity.Metrics.Linearized

open scoped SpaceTime

local notation "τ" => (Sum.inl 0 : FrameIndex)
local notation "sp" => (Sum.inr : Fin 3 → FrameIndex)

/-!
## A. Radial derivatives
-/

open Filter Topology

/-- Squared spatial distance from the spin source. -/
noncomputable def spinRadiusSq (x : SpaceTime 3) : ℝ :=
  ∑ i, x (sp i) * x (sp i)

/-- Spatial radius in the chosen inertial coordinates. -/
noncomputable def spinRadius (x : SpaceTime 3) : ℝ := Real.sqrt (spinRadiusSq x)

variable {x : SpaceTime 3}

private lemma radiusDiff (x : SpaceTime 3) : DifferentiableAt ℝ spinRadiusSq x := by
  have hd (i : Fin 3) := SpaceTime.differentiableAt_coord (sp i) x
  unfold spinRadiusSq
  rw [show (fun y : SpaceTime 3 => ∑ i, y (sp i) * y (sp i)) =
      fun y => y (sp 0) * y (sp 0) + y (sp 1) * y (sp 1) + y (sp 2) * y (sp 2) from
      funext fun _ => Fin.sum_univ_three _]
  exact (((hd 0).mul (hd 0)).add ((hd 1).mul (hd 1))).add ((hd 2).mul (hd 2))

private lemma dr (h : 0 < spinRadiusSq x) (i : Fin 3) :
    ∂_ (sp i) spinRadius x = x (sp i) / spinRadius x := by
  have hr : DifferentiableAt ℝ spinRadius x := (radiusDiff x).sqrt h.ne'
  have he : (fun y => spinRadius y * spinRadius y) =ᶠ[𝓝 x] spinRadiusSq := by
    filter_upwards [(radiusDiff x).continuousAt.eventually (Ioi_mem_nhds h)] with y hy
    exact Real.mul_self_sqrt (le_of_lt hy)
  have hs := SpaceTime.deriv_congr_nhds (sp i) he
  have hd (k : Fin 3) := SpaceTime.differentiableAt_coord (sp k) x
  rw [SpaceTime.deriv_mul_at _ hr hr] at hs
  unfold spinRadiusSq at hs
  rw [SpaceTime.deriv_sum_at _ (fun k y => y (sp k) * y (sp k))
    (fun k => (hd k).mul (hd k))] at hs
  have hm (k : Fin 3) := SpaceTime.deriv_mul_at (sp i) (hd k) (hd k)
  simp only [hm, SpaceTime.deriv_apply_self, Sum.inr.injEq, mul_ite, ite_mul, zero_mul,
    mul_zero, one_mul, mul_one] at hs
  apply (eq_div_iff (show spinRadius x ≠ 0 from (Real.sqrt_pos.mpr h).ne')).2
  simp [Finset.sum_add_distrib] at hs
  linarith only [hs]

/-!
## B. Dipole curl
-/

/-- Components of spin cross position. -/
noncomputable def spinCross (J : Fin 3 → ℝ) (k : Fin 3) (x : SpaceTime 3) : ℝ :=
  J (k + 1) * x (sp (k + 2)) - J (k + 2) * x (sp (k + 1))

/-- Exterior time-space metric column in geometric units. -/
noncomputable def spinShift (J : Fin 3 → ℝ) (k : Fin 3) (x : SpaceTime 3) : ℝ :=
  2 * spinCross J k x / spinRadius x ^ 3

/-- Dipolar precession in Cartesian components. -/
noncomputable def lenseThirring (J : Fin 3 → ℝ) (i : Fin 3) (x : SpaceTime 3) : ℝ :=
  (3 * x (sp i) * (∑ k, J k * x (sp k)) - J i * spinRadiusSq x) / spinRadius x ^ 5

private lemma dshift (J : Fin 3 → ℝ) (h : 0 < spinRadiusSq x) (i k : Fin 3) :
    ∂_ (sp i) (spinShift J k) x =
      (2 * (J (k + 1) * (if i = k + 2 then 1 else 0) -
        J (k + 2) * (if i = k + 1 then 1 else 0)) * spinRadiusSq x -
        6 * spinCross J k x * x (sp i)) / spinRadius x ^ 5 := by
  have hu := SpaceTime.differentiableAt_coord (sp (k + 2)) x
  have hv := SpaceTime.differentiableAt_coord (sp (k + 1)) x
  have ha := hu.const_mul (J (k + 1))
  have hb := hv.const_mul (J (k + 2))
  have hc : DifferentiableAt ℝ (spinCross J k) x := ha.sub hb
  have hr : DifferentiableAt ℝ spinRadius x := (radiusDiff x).sqrt h.ne'
  have hn : spinRadius x ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  have hs : spinRadius x ^ 2 = spinRadiusSq x := Real.sq_sqrt h.le
  have hd : DifferentiableAt ℝ (fun y => spinRadius y ^ 3) x := hr.pow 3
  unfold spinShift
  rw [SpaceTime.deriv_div_at _ (hc.const_mul 2) hd (pow_ne_zero _ hn),
    SpaceTime.deriv_cube_at _ hr, dr h, SpaceTime.deriv_const_mul_at _ _ hc]
  unfold spinCross
  rw [SpaceTime.deriv_sub_at _ ha hb, SpaceTime.deriv_const_mul_at _ _ hu,
    SpaceTime.deriv_const_mul_at _ _ hv, SpaceTime.deriv_apply_self, SpaceTime.deriv_apply_self]
  simp only [Sum.inr.injEq, ← hs]
  field_simp
  ring

/-- Half the curl of the spin shift equals the Lense–Thirring dipole off the source. -/
lemma lenseThirring_curl (J : Fin 3 → ℝ) (h : 0 < spinRadiusSq x) (i : Fin 3) :
    ∂_ (sp (i + 1)) (spinShift J (i + 2)) x -
      ∂_ (sp (i + 2)) (spinShift J (i + 1)) x = 2 * lenseThirring J i x := by
  rw [dshift J h, dshift J h]
  fin_cases i <;> norm_num [lenseThirring, spinCross, spinRadiusSq, Fin.sum_univ_three] <;> ring

/-!
## C. Stationary curvature
-/

/-- For a stationary spatial metric with the dipole shift, magnetic curvature is
the gradient of the precession field. -/
lemma lenseThirring_tide {P : MetricPerturbation 3} (J : Fin 3 → ℝ)
    (h : 0 < spinRadiusSq x) (hp : P.IsC2At x)
    (hs : ∀ a b : Fin 3, ∀ᶠ y in 𝓝 x, ∂_ τ (fun z => P.hComp z (sp a) (sp b)) y = 0)
    (ha : ∀ k : Fin 3, (fun y => P.hComp y (sp k) τ) =ᶠ[𝓝 x] spinShift J k)
    (i j : Fin 3) :
    2 * magneticBlock (loweredCurvature P x) i j =
      ∂_ (sp i) (fun y => 2 * lenseThirring J j y) x := by
  have he : P.columnCurl τ (j + 1) (j + 2) =ᶠ[𝓝 x] fun y => 2 * lenseThirring J j y := by
    filter_upwards [(radiusDiff x).continuousAt.eventually (Ioi_mem_nhds h),
      eventually_eventually_nhds.mpr (ha (j + 1)),
      eventually_eventually_nhds.mpr (ha (j + 2))] with y hy h₁ h₂
    unfold MetricPerturbation.columnCurl
    rw [SpaceTime.deriv_congr_nhds _ h₂, SpaceTime.deriv_congr_nhds _ h₁,
      lenseThirring_curl J hy]
  rw [← SpaceTime.deriv_congr_nhds _ he, ← linearizedRiemann_mixed_stationary hp hs]
  simp [magneticBlock, loweredCurvature]

end GeneralRelativity.Metrics.Linearized
