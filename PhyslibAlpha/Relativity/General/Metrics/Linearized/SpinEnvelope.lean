/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Linearized.SpinRecovery

/-!
# Sharp recovery with a prescribed decay envelope

Even a fixed positive amplitude budget cannot remove a linear blind direction.

## i. Overview

We choose an invisible nonzero curvature, realize its record by regular packets
and rescale by a strictly positive number chosen after computing the envelope.
The same instrument remains blind and the prescribed bound holds at all times.

## ii. Key results

- `localized_budget_blind` fixes the ceiling before quantifying over the witness.
- `vacuumFrame_scale` keeps the algebraic vacuum conditions under rescaling.

## iii. Table of contents

- A. Homogeneity
- B. Fixed positive budget

## iv. References

* Direct derivation using the component conventions in the imported modules.
-/

@[expose] public section

namespace GeneralRelativity.Metrics.Linearized

open scoped SpaceTime

/-!
## A. Homogeneity
-/

noncomputable section

/-- Scaling all entries preserves the homogeneous vacuum equations in a frame. -/
lemma vacuumFrame_scale {R : CurvatureArray} (h : VacuumFrame R) (s : ℝ) :
    VacuumFrame (s • R) where
  skew a b c e := by
    change s * R a b c e = -(s * R a b e c)
    rw [h.skew a b c e, mul_neg]
  swap a b c e := congrArg (fun r => s * r) (h.swap a b c e)
  cyclic a b c e := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, h.cyclic, mul_zero]
  ricci a b := by
    have hr := h.ricci a b
    unfold frameRicci at hr ⊢
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← mul_sub, hr, mul_zero]

private lemma spin_scale (s : ℝ) (F : SpinField) :
    spinObservation ((s : ℂ) • F) = s • spinObservation F := by
  have he (k : Fin 5) : spinContrasts (spinSlice ((s : ℂ) • F) 0 0 0 0) k =
      (s : ℂ) * spinContrasts (spinSlice F 0 0 0 0) k := by
    fin_cases k <;> simp [spinSlice, spinContrasts] <;> ring
  apply Prod.ext <;> funext k <;> simp only [spinObservation, he] <;> simp

/-!
## B. Fixed positive budget
-/

/-- One envelope constant controls all complex spinor components on the whole real slice. -/
def SpinBudget (F : SpinField) (M : ℝ) : Prop :=
  ∀ (t x y z : ℝ) (j : Fin 5),
    ‖spinSlice F t x y z j‖ * Real.sqrt (1 + x ^ 2 + y ^ 2 + z ^ 2) ≤ M

private lemma fit_budget {F : SpinField} (h : SpinDecay F) {M : ℝ} (hm : 0 < M) :
    ∃ s : ℝ, 0 < s ∧ SpinBudget ((s : ℂ) • F) M := by
  obtain ⟨K, hk, he⟩ := h
  let s := M / (K + 1)
  have hs : 0 < s := by unfold s; positivity
  refine ⟨s, hs, ?_⟩
  intro t x y z j
  change ‖(s : ℂ) * spinSlice F t x y z j‖ * _ ≤ M
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, mul_assoc]
  exact (mul_le_mul_of_nonneg_left ((he t x y z j).trans (le_add_of_nonneg_right
    zero_le_one)) hs.le).trans_eq (div_mul_cancel₀ M (show K + 1 ≠ 0 by positivity))

/-- Every instrument with fewer than ten linear outputs misses nonzero curvature
at the origin even under an arbitrarily small prescribed positive envelope. -/
lemma localized_budget_blind {M : ℝ} (hm : 0 < M) {n : ℕ} (hn : n < 10)
    (L : CurvatureArray →ₗ[ℝ] (Fin n → ℝ)) :
    ∃ F, LocalizedSpin F ∧ SpinBudget F M ∧ vacuumDecode (spinObservation F) ≠ 0 ∧
      L (vacuumDecode (spinObservation F)) = 0 := by
  obtain ⟨P, hp, hv, R, hr, hl, he⟩ := exists_invisible_vacuum_curvature hn L
  have hf := vacuumFrame_linearized (hp 0) hv
  rw [he] at hf
  obtain ⟨F, ha, hu⟩ := localized_readings (vacuumRead R)
  obtain ⟨s, hs, hb⟩ := fit_budget ha.decay hm
  have hw : vacuumRead (s • R) = s • vacuumRead R := vacuumInstrument.map_smul s R
  have hd : vacuumDecode (spinObservation ((s : ℂ) • F)) = s • R := by
    rw [spin_scale, hu, ← hw, vacuumFrame_decode (vacuumFrame_scale hf s)]
  refine ⟨_, ha.scale (s : ℂ), hb, ?_, ?_⟩
  · rw [hd]
    exact smul_ne_zero hs.ne' hr
  · rw [hd, map_smul, hl, smul_zero]

end

end GeneralRelativity.Metrics.Linearized
