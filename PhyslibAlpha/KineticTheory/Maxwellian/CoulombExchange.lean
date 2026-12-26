/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.KineticTheory.Maxwellian.Basic
public import PhyslibAlpha.KineticTheory.Maxwellian.ScreenedCoulomb
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Heat transferred by screened elastic collisions

Derive the signed energy weight in the Maxwellian transport integral.

## i. Overview

Use thermal energies T and S, masses a and b and velocities relative to
the common drift. Write c for the centre of mass velocity and v for the
incoming relative velocity. Completing the square in the joint Maxwellian
gives a spherical conditional law centred at a multiple of v. Pair opposite
fluctuations about that centre. For elastic deflection to w, the paired
mean is independent of the fluctuation, even before thermal averaging.
All dimensional inputs must be in coherent units. T and S are energies,
K has units of energy times length and the rate has units of energy times
volume per time.

The radial law and the scattering law are the inputs in ScreenedCoulomb.
The rate below is per pair. The screening average must be finite for its
interpretation as a physical rate.

## ii. Key results

- `collision_exponent` separates the two quadratic forms.
- `conditional_heat` computes the mean energy loss at fixed deflection.
- `collision_heat_eq` evaluates the signed rate including both masses.

## iii. Table of contents

- A. Relative coordinates
- B. Energy loss
- C. Thermal rate

## iv. References

* Geant4 Collaboration, Physics Reference Manual, Single Scattering, Screened
  Coulomb Potential and NIEL, equations (72) to (75), for the angular law.
  [ref: geant4_screened_coulomb]
-/

@[expose] public noncomputable section

namespace KineticTheory

open Real MeasureTheory

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-!

## A. Relative coordinates

-/

/-- Reduced mass of the pair. -/
def pairMass (a b : ℝ) : ℝ := a * b / (a + b)

/-- Variance of one relative velocity component. -/
def relativeVariance (a b T S : ℝ) : ℝ := T / a + S / b

/-- Convert physical temperatures into the thermal energies used below. -/
lemma relativeVariance_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (kB : BoltzmannConstant) (T S : Temperature) :
    relativeVariance a b ((kB : ℝ) * (T : ℝ)) ((kB : ℝ) * (S : ℝ)) =
      (velocityVariance a kB T : ℝ) + (velocityVariance b kB S : ℝ) := by
  rw [relativeVariance, coe_velocityVariance ha, coe_velocityVariance hb]

/-- Conditional centre coefficient divided by the reduced mass. -/
def centreSlope (a b T S : ℝ) : ℝ := (T - S) / (a * S + b * T)

/-- The negative log of the Maxwellian pair weight up to its constant. -/
lemma collision_exponent {a b T S : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < T) (hs : 0 < S) (c v : V) :
    a / (2 * T) * ‖c + (b / (a + b)) • v‖ ^ 2 +
      b / (2 * S) * ‖c - (a / (a + b)) • v‖ ^ 2 =
    (a / (2 * T) + b / (2 * S)) * ‖c - (pairMass a b * centreSlope a b T S) • v‖ ^ 2 +
      ‖v‖ ^ 2 / (2 * relativeVariance a b T S) := by
  rw [show relativeVariance a b T S = (a * S + b * T) / (a * b) by
    unfold relativeVariance
    field_simp
    ring]
  simp only [norm_add_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, real_inner_smul_right, pairMass, centreSlope]
  field_simp
  ring

/-!

## B. Energy loss

-/

/-- Energy lost by the first particle in an elastic deflection from v to w. -/
def collisionLoss (a b : ℝ) (c v w : V) : ℝ :=
  a / 2 * (‖c + (b / (a + b)) • v‖ ^ 2 - ‖c + (b / (a + b)) • w‖ ^ 2)

lemma collision_loss_eq (a b : ℝ) (c v w : V) (hw : ‖w‖ = ‖v‖) :
    collisionLoss a b c v w = pairMass a b * inner ℝ c (v - w) := by
  simp only [collisionLoss, norm_add_sq_real, norm_smul, hw, real_inner_smul_right,
    inner_sub_right, pairMass, div_eq_mul_inv]
  ring

/-- The mean energy loss at a fixed squared half-angle sine s. -/
lemma conditional_heat (a b T S s : ℝ) (u v w : V) (hw : ‖w‖ = ‖v‖)
    (hd : ‖v - w‖ ^ 2 = 4 * s * ‖v‖ ^ 2) :
    let c := (pairMass a b * centreSlope a b T S) • v
    (collisionLoss a b (c + u) v w + collisionLoss a b (c - u) v w) / 2 =
      2 * s * ‖v‖ ^ 2 * (pairMass a b ^ 2 * centreSlope a b T S) := by
  have h : inner ℝ v (v - w) = 2 * s * ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, hw] at hd
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
    linarith
  dsimp only
  rw [collision_loss_eq _ _ _ _ _ hw, collision_loss_eq _ _ _ _ _ hw, inner_add_left,
    inner_sub_left, real_inner_smul_left, h]
  ring

/-- Integrate against any symmetric conditional fluctuation law with a
finite first loss moment. No evaluation of a Gaussian normalizer is needed. -/
lemma integral_conditional_heat (a b T S s : ℝ) (v w : V) (hw : ‖w‖ = ‖v‖)
    (hd : ‖v - w‖ ^ 2 = 4 * s * ‖v‖ ^ 2) {ν : Measure V} [IsProbabilityMeasure ν]
    (hn : MeasurePreserving (MeasurableEquiv.neg V) ν ν)
    (hi : Integrable (fun u => collisionLoss a b
      ((pairMass a b * centreSlope a b T S) • v + u) v w) ν) :
    (∫ u, collisionLoss a b ((pairMass a b * centreSlope a b T S) • v + u) v w ∂ν) =
      2 * s * ‖v‖ ^ 2 * (pairMass a b ^ 2 * centreSlope a b T S) := by
  let f := fun u => collisionLoss a b ((pairMass a b * centreSlope a b T S) • v + u) v w
  have h : (∫ u, (f u + (f ∘ MeasurableEquiv.neg V) u) / 2 ∂ν) =
      2 * s * ‖v‖ ^ 2 * (pairMass a b ^ 2 * centreSlope a b T S) := by
    have he (u : V) : (f u + (f ∘ MeasurableEquiv.neg V) u) / 2 =
        2 * s * ‖v‖ ^ 2 * (pairMass a b ^ 2 * centreSlope a b T S) := by
      have h' := conditional_heat a b T S s u v w hw hd
      simp only [sub_eq_add_neg] at h'
      exact h'
    simp_rw [he]
    simp
  change Integrable f ν at hi
  have he : (∫ u, (f ∘ MeasurableEquiv.neg V) u ∂ν) = ∫ u, f u ∂ν := hn.integral_comp' f
  rw [integral_div, integral_add hi (hn.integrable_comp_of_integrable hi), he,
    add_self_div_two] at h
  exact h

/-!

## C. Thermal rate

-/

/-- Per-pair energy transfer from the first species to the second. -/
def collisionHeat (K a b T S : ℝ) (A : ℝ → ℝ) : ℝ :=
  screenedRate K (pairMass a b) (relativeVariance a b T S)
    (pairMass a b ^ 2 * centreSlope a b T S) A

/-- Factor independent of both temperatures and the screening law. -/
def heatScale (K a b : ℝ) : ℝ := 8 * π * K ^ 2 * √b / (√π * √2 * a)

lemma collision_heat_eq (K : ℝ) {a b T S : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < T) (hs : 0 < S) {A : ℝ → ℝ} (hA : ∀ g, 0 < g → 0 < A g) :
    collisionHeat K a b T S A = heatScale K a b *
      ((T - S) / ((S + b / a * T) * √(S + b / a * T))) *
        effectiveLog (relativeVariance a b T S) A := by
  have hm : 0 < pairMass a b := by unfold pairMass; positivity
  have hd : 0 < relativeVariance a b T S := by unfold relativeVariance; positivity
  rw [collisionHeat, screened_rate_eq _ _ hm hd hA]
  congr 1
  rw [show relativeVariance a b T S = (S + b / a * T) / b by
    unfold relativeVariance
    field_simp
    ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div (by positivity)]
  unfold heatScale centreSlope
  field_simp

/-- Every positive effective logarithm occurs for some constant screening.
This is a realization within the angular law, without a plasma density model. -/
lemma constant_screening_exists {L : ℝ} (hl : 0 < L) :
    ∃ A : ℝ, 0 < A ∧ ∀ D, effectiveLog D (fun _ => A) = L := by
  let f := fun z : ℝ => (z - (1 - exp (-z))) / 2
  have hc : ContinuousOn f (Set.Icc (2 * L) (2 * L + 1)) := by unfold f; fun_prop
  have h₁ : f (2 * L) ≤ L := by
    unfold f
    linarith [Real.exp_le_one_iff.mpr (show -(2 * L) ≤ 0 by linarith)]
  have h₂ : L ≤ f (2 * L + 1) := by unfold f; linarith [Real.exp_pos (-(2 * L + 1))]
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc (by linarith) hc ⟨h₁, h₂⟩
  have h : 0 < exp z - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith [hz.1]))
  refine ⟨1 / (exp z - 1), by positivity, fun D => ?_⟩
  rw [effectiveLog_const, transportLog,
    show (1 / (exp z - 1) + 1) / (1 / (exp z - 1)) = exp z by field_simp; ring,
    Real.log_exp, show 1 / (1 / (exp z - 1) + 1) = 1 - exp (-z) by
      rw [Real.exp_neg]
      field_simp
      ring]
  exact he

end KineticTheory
