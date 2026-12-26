/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Bondi.AngularMemory
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The electric null memory of quadrupolar news

Invert the squared quadrupole after removing its angular mean.

## i. Overview

The polar news pattern is proportional to 1 - x² with x the cosine of
colatitude. Its squared profile has mean 8/15 and zero dipole. We isolate
the radiation contribution, with that monopole removed, before inversion.
The total memory can differ because the angular mass aspect can also change.

## ii. Key results

- `quadrupole_radiation` computes the time-integrated source.
- `quadrupole_inversion` recovers the unique interior electric memory.
- `quadrupole_monopole` forces the constant correction from regularity.

## iii. Table of contents

- A. Flux and regular solution
- B. Uniqueness and normalization

## iv. References

* Direct consequence of the vacuum constraint in `Bondi.Memory`.
-/

@[expose] public section

namespace GeneralRelativity.Bondi

open Set

/-!
## A. Flux and regular solution
-/

/-- Squared quadrupole with its monopole removed. -/
noncomputable def quadrupoleSource (E x : ℝ) : ℝ := E * ((1 - x ^ 2) ^ 2 - 8 / 15)

/-- Electric shear contribution in an orthonormal polar frame. -/
noncomputable def quadrupoleMemory (E x : ℝ) : ℝ :=
  E * (1 - x ^ 2) * (x ^ 2 - 3) / 30

/-- Both polarizations may have independent time profiles. -/
lemma quadrupole_radiation (p q : ℝ → ℝ) (a b x : ℝ) :
    radiation (fun t => (1 - x ^ 2) * p t) (fun t => (1 - x ^ 2) * q t) a b =
      (1 - x ^ 2) ^ 2 * radiation p q a b := by
  unfold radiation
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  ring

/-- A polynomial solution satisfying both conditions at each pole. -/
lemma quadrupole_regular (E : ℝ) :
    RegularMemory (quadrupoleSource E) (fun x => (1 - x ^ 2) * quadrupoleMemory E x) := by
  let V := fun x : ℝ => E * (6 * x ^ 5 - 20 * x ^ 3 + 14 * x) / 30
  refine ⟨V, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x _
    have h := hasDerivAt_id' x
    have hw := (h.pow 2).const_sub 1
    have hd := (((hw.const_mul E).mul ((h.pow 2).sub_const 3)).div_const 30)
    convert hw.mul hd using 1
    all_goals first | rfl | (norm_num [V, Pi.pow_apply]; ring)
  · intro x _
    have h := hasDerivAt_id' x
    have hw := (((h.pow 5).const_mul 6).sub ((h.pow 3).const_mul 20)).add (h.const_mul 14)
    convert (hw.const_mul E).div_const 30 using 1
    all_goals first | rfl | (norm_num [quadrupoleSource, Pi.pow_apply]; ring)
  · norm_num
  · norm_num [V]
  · norm_num
  · norm_num [V]

/-!
## B. Uniqueness and normalization
-/

private lemma source_continuous (E : ℝ) : Continuous (quadrupoleSource E) := by
  unfold quadrupoleSource
  exact continuous_const.mul ((continuous_const.sub (continuous_id.pow 2)).pow 2 |>.sub
    continuous_const)

/-- Regularity fixes the electric memory away from the coordinate singularities. -/
lemma quadrupole_inversion {E : ℝ} {C : ℝ → ℝ}
    (h : RegularMemory (quadrupoleSource E) (fun x => (1 - x ^ 2) * C x))
    {x : ℝ} (hx : x ∈ Ioo (-1) 1) : C x = quadrupoleMemory E x := by
  have hp : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  apply mul_left_cancel₀ hp.ne'
  exact (angular_reconstruction h (source_continuous E) (Ioo_subset_Icc_self hx)).trans
    (angular_reconstruction (quadrupole_regular E) (source_continuous E)
      (Ioo_subset_Icc_self hx)).symm

/-- Regularity forces the subtracted constant even if it is left unspecified. -/
lemma quadrupole_monopole {E c : ℝ} {H : ℝ → ℝ}
    (h : RegularMemory (fun x => E * (1 - x ^ 2) ^ 2 - c) H) :
    c = 8 * E / 15 := by
  have hf : Continuous (fun x : ℝ => E * (1 - x ^ 2) ^ 2 - c) :=
    (continuous_const.mul ((continuous_const.sub (continuous_id.pow 2)).pow 2)).sub
      continuous_const
  have he := ((regular_memory_iff hf).mp ⟨H, h⟩).1
  have hz := ((regular_memory_iff (source_continuous E)).mp
    ⟨_, quadrupole_regular E⟩).1
  have hd : (fun x : ℝ => E * (1 - x ^ 2) ^ 2 - c) =
      fun x => quadrupoleSource E x + (8 * E / 15 - c) := by
    funext x
    unfold quadrupoleSource
    ring
  have hi : Continuous (fun _ : ℝ => 8 * E / 15 - c) := continuous_const
  rw [hd, intervalIntegral.integral_add ((source_continuous E).intervalIntegrable _ _)
    (hi.intervalIntegrable _ _), hz, intervalIntegral.integral_const, smul_eq_mul] at he
  linarith

end GeneralRelativity.Bondi
