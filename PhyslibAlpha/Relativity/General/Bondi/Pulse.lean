/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Bondi.Quadrupole

/-!
# Quadrupole pulses with equal integrated flux and opposite shear changes

A one-parameter family realizes cancellation and sign ambiguity in vacuum balance.

## i. Overview

On the window [0,1] the news vanishes at both endpoints. The parameter s is
the signed net shear change at the equator. Its square alone enters the
integrated radiation, which is strictly positive there even at s = 0.
The change in the angle-dependent mass aspect accounts for the difference.
These are histories for the reduced constraint on null infinity. We make
no stationary endpoint or spacetime existence claim.

## ii. Key results

- `pulse_balance` realizes the vacuum constraint at each angle.
- `pulse_degeneracy` gives equal flux and opposite total shear changes.
- `pulse_cancellation` gives a positive radiation term and zero net memory.

## iii. Table of contents

- A. Time profiles
- B. The vacuum constraint
- C. Equal flux and cancellation

## iv. References

* Direct consequence of the vacuum constraint in `Bondi.Memory`.
-/

@[expose] public section

namespace GeneralRelativity.Bondi

open Set

/-!
## A. Time profiles
-/

/-- Time dependence of the plus news, before multiplication by the angular profile. -/
noncomputable def pulseNews (s t : ℝ) : ℝ := t * (1 - t) * (1 - 2 * t + 6 * s)

/-- Shear with vanishing initial value. -/
noncomputable def pulseShear (s x t : ℝ) : ℝ :=
  (1 - x ^ 2) * (t ^ 4 / 2 + (-2 * s - 1) * t ^ 3 + (3 * s + 1 / 2) * t ^ 2)

/-- The news really is the time derivative of the shear. -/
lemma pulse_derivative (s x t : ℝ) :
    HasDerivAt (pulseShear s x) ((1 - x ^ 2) * pulseNews s t) t := by
  have h := hasDerivAt_id' t
  have hd := ((h.pow 4).div_const 2).add ((h.pow 3).const_mul (-2 * s - 1))
  convert (hd.add ((h.pow 2).const_mul (3 * s + 1 / 2))).const_mul (1 - x ^ 2) using 1
  all_goals first | rfl | (norm_num [pulseNews]; ring)

private lemma news_continuous (s : ℝ) : Continuous (pulseNews s) := by
  unfold pulseNews
  exact (continuous_id.mul (continuous_const.sub continuous_id)).mul
    ((continuous_const.sub (continuous_const.mul continuous_id)).add continuous_const)

/-- Exact energy of the temporal profile. -/
lemma pulse_energy (s : ℝ) :
    radiation (pulseNews s) (fun _ => 0) 0 1 = 6 * s ^ 2 / 5 + 1 / 210 := by
  let A := 36 * s ^ 2 / 5 + 12 * s + 13 / 5
  let B := -18 * s ^ 2 - 12 * s - 3 / 2
  let D := 12 * s ^ 2 + 4 * s + 1 / 3
  let F := fun t : ℝ =>
    4 / 7 * t ^ 7 + (-4 * s - 2) * t ^ 6 + A * t ^ 5 + B * t ^ 4 + D * t ^ 3
  have hf (t : ℝ) : HasDerivAt F (pulseNews s t ^ 2 + (0 : ℝ) ^ 2) t := by
    have h := hasDerivAt_id' t
    have hd := ((h.pow 7).const_mul (4 / 7)).add ((h.pow 6).const_mul (-4 * s - 2))
    have he := (hd.add ((h.pow 5).const_mul A)).add ((h.pow 4).const_mul B)
    convert he.add ((h.pow 3).const_mul D) using 1
    all_goals first | rfl | (norm_num [A, B, D, pulseNews]; ring)
  have hc : Continuous (fun t => pulseNews s t ^ 2 + (0 : ℝ) ^ 2) :=
    ((news_continuous s).pow 2).add continuous_const
  unfold radiation
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t)
    (hc.intervalIntegrable _ _)]
  norm_num [F, A, B, D]
  ring

/-!
## B. The vacuum constraint
-/

/-- Mass aspect with zero initial value. An arbitrary time-independent term can be added. -/
noncomputable def pulseMass (s x t : ℝ) : ℝ :=
  ((12 * x ^ 2 - 4) * pulseShear s 0 t -
    radiation (fun u => (1 - x ^ 2) * pulseNews s u) (fun _ => 0) 0 t) / 4

/-- The factor 12x² - 4 is the second derivative of the squared polar weight. -/
lemma pulse_balance (s x : ℝ) :
    VacuumBalance (pulseMass s x) (fun t => (12 * x ^ 2 - 4) * pulseShear s 0 t)
      (fun t => (12 * x ^ 2 - 4) * pulseNews s t)
      (fun t => (1 - x ^ 2) * pulseNews s t) (fun _ => 0) := by
  let p := fun t => (1 - x ^ 2) * pulseNews s t
  have hp : Continuous p := continuous_const.mul (news_continuous s)
  have hd (t : ℝ) : HasDerivAt (fun u => (12 * x ^ 2 - 4) * pulseShear s 0 u)
      ((12 * x ^ 2 - 4) * pulseNews s t) t := by
    have h := pulse_derivative s 0 t
    norm_num at h
    exact h.const_mul _
  refine ⟨hp, continuous_const, hd, fun t => ?_⟩
  have hc : Continuous (fun u => p u ^ 2 + (0 : ℝ) ^ 2) := (hp.pow 2).add continuous_const
  have hr : HasDerivAt (fun u => radiation p (fun _ => 0) 0 u) (p t ^ 2 + (0 : ℝ) ^ 2) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  exact ((hd t).sub hr).div_const 4

/-!
## C. Equal flux and cancellation
-/

/-- The news vanishes at the cuts and the net shear change depends linearly on s. -/
lemma pulse_endpoints (s x : ℝ) :
    pulseNews s 0 = 0 ∧ pulseNews s 1 = 0 ∧
      pulseShear s x 1 - pulseShear s x 0 = (1 - x ^ 2) * s := by
  norm_num [pulseNews, pulseShear]
  ring

/-- The full mass and radiation source reconstructs the actual change of shear,
including both pole conditions. -/
lemma pulse_reconstruction (s : ℝ) :
    RegularMemory (fun x => 4 * (pulseMass s x 1 - pulseMass s x 0) +
      (1 - x ^ 2) ^ 2 * (6 * s ^ 2 / 5 + 1 / 210))
      (fun x => (1 - x ^ 2) * (pulseShear s x 1 - pulseShear s x 0)) := by
  have hm (x : ℝ) := memory_balance (pulse_balance s x) 0 1
  have he (x : ℝ) := quadrupole_radiation (pulseNews s) (fun _ => 0) 0 1 x
  simp only [mul_zero, pulse_energy] at he
  have hs (x : ℝ) := (pulse_endpoints s x).2.2
  simp only [he, ← mul_sub, hs] at hm
  simp only [← hm, hs]
  let V := fun x : ℝ => 4 * s * (x ^ 3 - x)
  refine ⟨V, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x _
    have hw := ((hasDerivAt_id' x).pow 2).const_sub 1
    convert hw.mul (hw.mul_const s) using 1
    all_goals first | rfl | (norm_num [V]; ring)
  · intro x _
    have h := hasDerivAt_id' x
    convert (((h.pow 3).sub h).const_mul (4 * s)) using 1
    all_goals first | rfl | (norm_num; ring)
  · norm_num
  · norm_num [V]
  · norm_num
  · norm_num [V]

/-- Changing the sign of the net shear leaves the entire integrated radiation sky fixed. -/
lemma pulse_degeneracy (s x : ℝ) :
    radiation (fun t => (1 - x ^ 2) * pulseNews s t) (fun _ => 0) 0 1 =
      radiation (fun t => (1 - x ^ 2) * pulseNews (-s) t) (fun _ => 0) 0 1 ∧
    pulseShear s x 1 - pulseShear s x 0 =
      -(pulseShear (-s) x 1 - pulseShear (-s) x 0) := by
  have he (v : ℝ) := quadrupole_radiation (pulseNews v) (fun _ => 0) 0 1 x
  simp only [mul_zero, pulse_energy] at he
  rw [he, he, (pulse_endpoints s x).2.2, (pulse_endpoints (-s) x).2.2]
  constructor <;> ring

/-- At the equator the radiation term is positive and exactly offset by the mass change. -/
lemma pulse_cancellation :
    pulseShear 0 0 1 - pulseShear 0 0 0 = 0 ∧
    radiation (pulseNews 0) (fun _ => 0) 0 1 = 1 / 210 ∧
    4 * (pulseMass 0 0 1 - pulseMass 0 0 0) = -(1 / 210) := by
  have h := memory_balance (pulse_balance 0 0) 0 1
  norm_num [pulse_energy, pulseShear] at h
  rw [(pulse_endpoints 0 0).2.2, pulse_energy]
  norm_num
  linarith

end GeneralRelativity.Bondi
