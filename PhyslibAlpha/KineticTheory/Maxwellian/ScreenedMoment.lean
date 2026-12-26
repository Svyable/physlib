/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.BoronScreening
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# One-sided formula for screened exchange activity

Reduce the Maxwellian second exchange moment to an incoming half-space integral.

## i. Overview

At a fixed relative velocity v and elastic deflection to w, reflect the
centre of mass velocity c across the bisector plane. This is an isometry
that exchanges the two populations and reverses the energy transfer q.
For the hotter first species, detailed balance selects the incoming weight
on the half-space q < 0. The other half makes exactly the same contribution.
The plane q = 0 contributes zero, including at forward scattering.

The formula keeps the screened flux factor and is pointwise in speed and
angle. It thus applies before any integration over those variables. As in
BoronScreening the common drift has been subtracted.

## ii. Key results

- `reflected_pair_weight` identifies the reverse population.
- `screened_moment_eq` removes the minimum and the outgoing population.

## iii. Table of contents

- A. Reflection and balance
- B. Half-space reduction

## iv. References

* Geant4 Collaboration, Physics Reference Manual, Single Scattering, Screened
  Coulomb Potential and NIEL, equations (72) to (75), for the angular law.
  [ref: geant4_screened_coulomb]
-/

@[expose] public noncomputable section

namespace KineticTheory

open Real MeasureTheory VelocityDistribution ClassicalMechanics.DirectConverter

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-!

## A. Reflection and balance

-/

/-- The incoming part of the squared moment where the first species gains energy. -/
def gainMoment (a b : ℝ) (f g : VelocityDistribution) (v w c : V) : ℝ :=
  let q := pairMass a b * inner ℝ c (v - w)
  if q < 0 then q ^ 2 * pairWeight f g (pairVelocities a b c v) else 0

lemma lesser_weight_split {P B d q : ℝ} (hp : 0 ≤ B) (hd : 0 < d)
    (he : P = B * exp (d * q)) :
    q ^ 2 * min P B = (if q < 0 then q ^ 2 * P else 0) +
      (if -q < 0 then (-q) ^ 2 * B else 0) := by
  rcases lt_trichotomy q 0 with h | h | h
  · have hl : P ≤ B := he.le.trans
      (mul_le_of_le_one_right hp (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos hd.le h.le)))
    rw [ite_eq_left h, ite_eq_right (by linarith : ¬ -q < 0),
      min_eq_left hl, add_zero]
  · simp [h]
  · have hl : B ≤ P := by
      rw [he]
      exact le_mul_of_one_le_right hp (Real.one_le_exp_iff.mpr (mul_pos hd h).le)
    rw [ite_eq_right h.not_gt, ite_eq_left (by linarith : -q < 0),
      min_eq_right hl, zero_add, neg_sq]

variable {a b n m : ℝ} {kB : BoltzmannConstant} {T S : Temperature}

local notation "F₁" => maxwellian a kB T n (0 : V)
local notation "F₂" => maxwellian b kB S m (0 : V)

lemma reflected_pair_weight (R : V ≃ₗᵢ[ℝ] V) (v w c : V) (hr : R w = v) :
    pairWeight F₁ F₂ (pairVelocities a b (R c) v) =
      pairWeight F₁ F₂ (pairVelocities a b c w) := by
  have hp := R.norm_map (c + (b / (a + b)) • w)
  have hm := R.norm_map (c - (a / (a + b)) • w)
  rw [map_add, map_smul, hr] at hp
  rw [map_sub, map_smul, hr] at hm
  simp only [pairWeight, pairVelocities, maxwellian_apply, sub_zero, hp, hm]

/-!

## B. Half-space reduction

-/

lemma screened_reflection (K A s : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hs : 0 < (S : ℝ)) (hst : (S : ℝ) < T) (hn : 0 < n) (hm : 0 < m)
    (R : V ≃ₗᵢ[ℝ] V) (v w c : V) (hv : R v = w) (hw : R w = v) :
    screenedActivity K A s a b F₁ F₂ c v w =
      4 * π * ‖v‖ * screenedSection K (pairMass a b) ‖v‖ A s *
        (gainMoment a b F₁ F₂ v w c + gainMoment a b F₁ F₂ v w (R c)) := by
  have ht := hs.trans hst
  have h : ‖w‖ = ‖v‖ := by rw [← hv, R.norm_map]
  have hq : energyTransfer a 0 (pairVelocities a b c v) (pairVelocities a b c w) =
      pairMass a b * inner ℝ c (v - w) := by
    rw [← collision_loss_eq _ _ _ _ _ h]
    simp only [energyTransfer, pairVelocities, velocityEnsemble_energy, sub_zero,
      collisionLoss, mul_sub]
  have hr : pairMass a b * inner ℝ (R c) (v - w) = -(pairMass a b * inner ℝ c (v - w)) := by
    have hi := R.inner_map_map c (w - v)
    rw [map_sub, hw, hv, ← neg_sub v w, inner_neg_right] at hi
    rw [hi, mul_neg]
  have he := maxwellian_pair_balance ha hb kB ht hs n m (elastic_pair ha hb c v w h)
  have hp := maxwellian_pairWeight_pos (kB := kB) (u := (0 : V)) ha hb ht hs hn hm
    (pairVelocities a b c w)
  rw [hq] at he
  simp only [screenedActivity, exchangeActivity, gainMoment, hq, hr,
    reflected_pair_weight R v w c hw, lesser_weight_split hp.le
      (inverseTemperature_gap_pos kB hs hst) he]

/-- The integrated activity equals twice a single incoming gain moment.
The required integrability concerns only that incoming moment. -/
lemma screened_moment_eq (K A s : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hs : 0 < (S : ℝ)) (hst : (S : ℝ) < T) (hn : 0 < n) (hm : 0 < m)
    (v w : V) (hw : ‖w‖ = ‖v‖) (hi : Integrable (gainMoment a b F₁ F₂ v w)) :
    (∫ c, screenedActivity K A s a b F₁ F₂ c v w) =
      8 * π * ‖v‖ * screenedSection K (pairMass a b) ‖v‖ A s *
        ∫ c, gainMoment a b F₁ F₂ v w c := by
  let R := (Submodule.span ℝ ({v - w} : Set V))ᗮ.reflection
  have h₁ : R v = w := Submodule.reflection_sub hw.symm
  have h₂ : R w = v := by rw [← h₁]; exact Submodule.reflection_reflection _ _
  have hp : MeasurePreserving R.toHomeomorph.toMeasurableEquiv volume volume := R.measurePreserving
  let f := gainMoment a b F₁ F₂ v w
  have he : (∫ c, (f ∘ R) c) = ∫ c, f c := hp.integral_comp' f
  have hj : Integrable (f ∘ R) := R.measurePreserving.integrable_comp_of_integrable hi
  simp_rw [screened_reflection K A s ha hb hs hst hn hm R v w _ h₁ h₂]
  rw [integral_const_mul]
  change _ * (∫ c, f c + (f ∘ R) c) = _ * (∫ c, f c)
  rw [integral_add hi hj, he]
  ring

end KineticTheory
