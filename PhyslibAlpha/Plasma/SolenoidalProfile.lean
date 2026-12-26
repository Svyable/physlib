/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.UniformMoment
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!

# Adiabatic stability from field geometry

Derive the profile conditions from unit direction and zero magnetic divergence.

## i. Overview

Factor the direction as `b = k • B`, where `B` includes the charge-to-mass
ratio. Differentiating the unit condition gives orthogonality, and the product
rule for the trace removes the divergence of `B`. Twice continuous
differentiability of the direction and reciprocal frequency suffices for the
regularity of the phase-space correction.

## ii. Key results

- `trace_product` expresses the divergence of a scaled magnetic field.
- `correction_smooth` supplies the continuous derivative of the primitive.
- `Profile.of_solenoidal` supplies the hypotheses of uniform moment stability.

## iii. Table of contents

- A. Differential identities
- B. Regularity and assembly

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics.
  [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public noncomputable section

namespace Plasma.Gyro

open Matrix

/-!

## A. Differential identities

-/

variable {b B : Vec → Vec} {k : Vec → ℝ} {z : Vec}

/-- Trace of the product rule for a scalar times a vector field. -/
lemma trace_product (hk : DifferentiableAt ℝ k z) (hB : DifferentiableAt ℝ B z) :
    jacTrace (fderiv ℝ (k • B) z) =
      k z * jacTrace (fderiv ℝ B z) + fderiv ℝ k z (B z) := by
  have he : (∑ i, B z i • (Pi.single i 1 : Vec)) = B z := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have ha : fderiv ℝ k z (B z) =
      ∑ i, B z i * fderiv ℝ k z (Pi.single i 1) := by
    have hd := congrArg (fderiv ℝ k z) he.symm
    simpa only [map_sum, map_smul, smul_eq_mul] using hd
  rw [(hk.hasFDerivAt.smul hB.hasFDerivAt).fderiv, jacTrace, jacTrace, ha,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change k z * fderiv ℝ B z (Pi.single i 1) i +
    fderiv ℝ k z (Pi.single i 1) * B z i = _
  rw [mul_comm _ (B z i)]

/-- The derivative of a unit direction lies in its orthogonal plane. -/
lemma tangent_of_unit (hb : Differentiable ℝ b) (hu : ∀ y, b y ⬝ᵥ b y = 1) (z w : Vec) :
    b z ⬝ᵥ fderiv ℝ b z w = 0 := by
  let r (s : ℝ) := z + s • w
  have hr : HasDerivAt r w 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add z)
  have hd := (hb (r 0)).hasFDerivAt.comp_hasDerivAt 0 hr
  have he := pairing_deriv hd hd
  have hz : (fun s => (b ∘ r) s ⬝ᵥ (b ∘ r) s) = fun _ => 1 := funext fun s => hu (r s)
  rw [hz] at he
  have ha := he.unique (hasDerivAt_const _ _)
  simp only [Function.comp_apply, r, zero_smul, add_zero] at ha
  rw [dotProduct_comm _ (b z)] at ha
  linarith

/-!

## B. Regularity and assembly

-/

private lemma dot_smooth {u v : Vec × Vec → Vec}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    ContDiff ℝ 1 (fun p => u p ⬝ᵥ v p) := by
  simp only [vec3_dotProduct]
  fun_prop

private lemma cross_smooth {u v : Vec × Vec → Vec}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    ContDiff ℝ 1 (fun p => u p ⨯₃ v p) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [cross_apply] <;> fun_prop

/-- The correction uses only first derivatives, so a twice smooth profile suffices. -/
lemma correction_smooth (hb : ContDiff ℝ 2 b) (hk : ContDiff ℝ 2 k) :
    ContDiff ℝ 1 (Function.uncurry (correction b k)) := by
  have hd : ContDiff ℝ 1 (fun p : Vec × Vec => b p.1) := (hb.of_le one_le_two).comp contDiff_fst
  have hc : ContDiff ℝ 1 (fun p : Vec × Vec => k p.1) := (hk.of_le one_le_two).comp contDiff_fst
  have hL : ContDiff ℝ 1 (fun p : Vec × Vec => fderiv ℝ b p.1) :=
    (hb.fderiv_right (m := 1) (by norm_num)).comp contDiff_fst
  have ha : ContDiff ℝ 1 (fun p : Vec × Vec => fderiv ℝ k p.1) :=
    (hk.fderiv_right (m := 1) (by norm_num)).comp contDiff_fst
  have hw : ContDiff ℝ 1 (fun p : Vec × Vec => p.2) := contDiff_snd
  have hu := dot_smooth hw hd
  have hp := hw.sub (hu.smul hd)
  have hj := cross_smooth hw hd
  have he := dot_smooth hw hw
  have h₁ := ((hc.neg.mul ((he.sub (hu.mul hu)).div_const 2)).mul (ha.clm_apply hj))
  have h₂ := ((hc.pow 2).mul (hu.mul hu)).mul (dot_smooth hj (hL.clm_apply hd))
  have h₃ := (((hc.pow 2).mul hu).div_const 4).mul
    ((dot_smooth hj (hL.clm_apply hp)).add (dot_smooth hp (hL.clm_apply hj)))
  exact (h₁.add h₂).add h₃

/-- A smooth unit direction factored through a differentiable solenoidal magnetic
field satisfies the uniform adiabatic stability hypotheses. -/
lemma Profile.of_solenoidal (hb : ContDiff ℝ 2 b) (hk : ContDiff ℝ 2 k)
    (hu : ∀ z, b z ⬝ᵥ b z = 1) (hB : Differentiable ℝ B)
    (hdiv : ∀ z, jacTrace (fderiv ℝ B z) = 0) (hf : b = k • B) : Profile b k := by
  have hs := correction_smooth hb hk
  have hd := hb.differentiable (by norm_num)
  have ha := hk.differentiable (by norm_num)
  refine ⟨hs, fun z w => ⟨hd z, ha z, tangent_of_unit hd hu z, ?_,
    hs.differentiable_one (z, w)⟩⟩
  rw [hf, trace_product (ha z) (hB z), hdiv, mul_zero, zero_add]
  change fderiv ℝ k z (k z • B z) = _
  rw [map_smul, smul_eq_mul]

end Plasma.Gyro
