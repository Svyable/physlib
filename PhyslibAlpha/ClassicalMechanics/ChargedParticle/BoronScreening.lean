/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.BoronExchange
public import PhyslibAlpha.KineticTheory.Maxwellian.CoulombExchange
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Screened exchange in a proton-boron mixture

Connect elastic collisions to two different moments in a two-temperature budget.

## i. Overview

The activity in BoronExchange is a squared transfer weighted by the smaller
of the forward and reverse populations. We give its screened differential
integrand using only the incoming population, then evaluate the signed first
moment separately using CoulombExchange. Azimuth is uniform, with the outgoing
direction specified at each angle. Relative speeds are in the same units
as the velocities in the pair distribution.

For the thermal rate use the power normalization of BoronRadiation, ion and
electron thermal energies T and S in keV and proton to boron density ratio r.
Assume fully stripped ions with mass ratio 11 and charge ratio 5. Use a rounded
electron to proton mass ratio of 0.00055. The normalized proton heat scale 15
is a model parameter. The positive unit conversion C takes a rate in energy
volume per time to the rate units of BoronRadiation before division by √T.
We assume the converted proton prefactor is 15. Each ion species can
have its own speed-dependent screening.

## ii. Key results

- `screened_activity_eq` reduces the differential second moment by detailed balance.
- `integrated_activity_bound` bounds the angular integral by the transport logarithm.
- `boron_exchange_eq` sums the screened heat rates with charge neutrality.

## iii. Table of contents

- A. Collision activity
- B. Thermal exchange

## iv. References

* S. Atzeni and J. Meyer-ter-Vehn, The Physics of Inertial Fusion, equations
  (1.62) to (1.65), table 1.3, page 19. [ref: atzeni_2004_inertial_fusion]
* S. E. Wurzel and S. C. Hsu, Progress toward fusion energy breakeven and gain
  as measured against the Lawson criterion, Appendix D, equations D1 to D3.
  [ref: wurzel_hsu_lawson]
* Geant4 Collaboration, Physics Reference Manual, Single Scattering, Screened
  Coulomb Potential and NIEL, equations (72) to (75), for the angular law.
  [ref: geant4_screened_coulomb]
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.DirectConverter

open Real MeasureTheory Set KineticTheory KineticTheory.VelocityDistribution

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-!

## A. Collision activity

-/

/-- Pair velocities in the common drift frame. -/
def pairVelocities (a b : ℝ) (c v : V) : V × V :=
  (c + (b / (a + b)) • v, c - (a / (a + b)) • v)

lemma elastic_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c v w : V) (hw : ‖w‖ = ‖v‖) :
    ConservesPairEnergy a b 0 (pairVelocities a b c v) (pairVelocities a b c w) := by
  simp only [ConservesPairEnergy, pairVelocities, velocityEnsemble_energy, sub_zero,
    norm_add_sq_real, norm_sub_sq_real, norm_smul, hw, real_inner_smul_right]
  field_simp
  ring

/-- Flux times differential cross section times exchange activity
per unit squared half-angle sine, with normalized azimuthal measure. -/
def screenedActivity (K A s a b : ℝ) (f g : VelocityDistribution) (c v w : V) : ℝ :=
  4 * π * ‖v‖ * screenedSection K (pairMass a b) ‖v‖ A s *
    exchangeActivity a 0 f g (pairVelocities a b c v, pairVelocities a b c w)

lemma screened_activity_eq (K A s : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (kB : BoltzmannConstant) {T S : Temperature} (ht : 0 < (T : ℝ)) (hs : 0 < (S : ℝ))
    {n m : ℝ} (hn : 0 < n) (hm : 0 < m) (c v w : V) (hw : ‖w‖ = ‖v‖) :
    let f := maxwellian a kB T n 0
    let g := maxwellian b kB S m 0
    let q := pairMass a b * inner ℝ c (v - w)
    screenedActivity K A s a b f g c v w =
      4 * π * ‖v‖ * screenedSection K (pairMass a b) ‖v‖ A s *
        (q ^ 2 * (pairWeight f g (pairVelocities a b c v) *
          min 1 (exp (-(((S.β kB : ℝ) - T.β kB) * q))))) := by
  have he := maxwellian_pair_balance ha hb kB ht hs n m (elastic_pair ha hb c v w hw)
  have hq : energyTransfer a 0 (pairVelocities a b c v) (pairVelocities a b c w) =
      pairMass a b * inner ℝ c (v - w) := by
    rw [← collision_loss_eq _ _ _ _ _ hw]
    simp only [energyTransfer, pairVelocities, velocityEnsemble_energy, sub_zero,
      collisionLoss, mul_sub]
  rw [hq] at he
  have hp := maxwellian_pairWeight_pos (u := (0 : V)) (kB := kB) ha hb ht hs hn hm
    (pairVelocities a b c v)
  simp only [screenedActivity, exchangeActivity, hq, mul_min_of_nonneg _ _ hp.le, mul_one]
  rw [he, mul_assoc _ (exp _) (exp _), ← exp_add, add_neg_cancel, exp_zero, mul_one]

/-- Angular bound on the actual squared moment. It holds for every choice
of outgoing azimuth as a function of s, so also for its azimuthal average. -/
lemma integrated_activity_bound (K : ℝ) {A a b : ℝ} (hA : 0 < A)
    (f g : VelocityDistribution) (c v : V) (w : ℝ → V)
    (hp : 0 ≤ pairWeight f g (pairVelocities a b c v))
    (hw : ∀ s ∈ Icc (0 : ℝ) 1, ‖w s‖ = ‖v‖)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, ‖v - w s‖ ^ 2 = 4 * s * ‖v‖ ^ 2)
    (hi : IntervalIntegrable (fun s => screenedActivity K A s a b f g c v (w s)) volume 0 1) :
    (∫ s in (0 : ℝ)..1, screenedActivity K A s a b f g c v (w s)) ≤
      (2 * pairMass a b ^ 2 * ‖c‖ ^ 2 * ‖v‖ ^ 3 * pairWeight f g (pairVelocities a b c v)) *
        (4 * π * K ^ 2 / (pairMass a b ^ 2 * ‖v‖ ^ 4) * transportLog A) := by
  rw [← screened_transport _ _ _ hA, screenedTransport, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one hi
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    have h₁ : ContinuousOn (fun s : ℝ => 4 * π * (2 * s)) (Icc 0 1) := by fun_prop
    have h₂ : ContinuousOn (fun s : ℝ => (A + s) ^ 2) (Icc 0 1) := by fun_prop
    have h₃ : ContinuousOn (fun s => screenedSection K (pairMass a b) ‖v‖ A s)
        (Icc 0 1) := by
      unfold screenedSection
      exact continuousOn_const.div h₂ (fun s hs => by
        have : 0 ≤ s := hs.1
        exact pow_ne_zero 2 (add_pos_of_pos_of_nonneg hA this).ne')
    exact continuousOn_const.mul (h₁.mul h₃)
  intro s hs
  have hq : energyTransfer a 0 (pairVelocities a b c v) (pairVelocities a b c (w s)) =
      pairMass a b * inner ℝ c (v - w s) := by
    rw [← collision_loss_eq _ _ _ _ _ (hw s hs)]
    simp only [energyTransfer, pairVelocities, velocityEnsemble_energy, sub_zero,
      collisionLoss, mul_sub]
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm c (v - w s)) 2
  rw [sq_abs, mul_pow, hd s hs] at h
  have hk : 0 ≤ screenedSection K (pairMass a b) ‖v‖ A s := by unfold screenedSection; positivity
  simp only [screenedActivity, exchangeActivity, hq, mul_pow]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (min_le_left _ _) (by positivity)) (by positivity)) ?_
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (sq_nonneg (pairMass a b))) hp) (by positivity)) ?_
  exact le_of_eq (by ring)

/-!

## B. Thermal exchange

-/

/-- Temperature dependence after dividing power by the square root of T.
Here y is the electron to ion temperature ratio and ε the mass ratio. -/
def ionDrag (ε T y : ℝ) : ℝ := (1 - y) / (T * ((y + ε) * √(y + ε)))

/-- Normalized ion to electron heat with two effective logarithms. -/
def boronExchange (Lp Lb T y r : ℝ) : ℝ :=
  15 * (r + 5) * (r * Lp * ionDrag 0.00055 T y + 25 / 11 * Lb * ionDrag 0.00005 T y)

lemma scaled_heat_eq (K : ℝ) {a b T y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < T) (hy : 0 < y) {A : ℝ → ℝ} (hA : ∀ g, 0 < g → 0 < A g) :
    collisionHeat K a b T (T * y) A / √T =
      heatScale K a b * effectiveLog (relativeVariance a b T (T * y)) A *
        ionDrag (b / a) T y := by
  rw [collision_heat_eq _ ha hb ht (by positivity) hA, ionDrag,
    show T * y + b / a * T = T * (y + b / a) by ring, Real.sqrt_mul ht.le]
  rw [show T - T * y = T * (1 - y) by ring]
  field_simp
  rw [Real.sq_sqrt ht.le]
  ring

lemma boron_exchange_eq (C K r : ℝ) {a b T y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < T) (hy : 0 < y) (hm : b / a = 0.00055) (hc : C * heatScale K a b = 15)
    {A B : ℝ → ℝ} (hA : ∀ g, 0 < g → 0 < A g) (hB : ∀ g, 0 < g → 0 < B g) :
    C * (r + 5) * (r * (collisionHeat K a b T (T * y) A / √T) +
      collisionHeat (5 * K) (11 * a) b T (T * y) B / √T) =
    boronExchange (effectiveLog (relativeVariance a b T (T * y)) A)
      (effectiveLog (relativeVariance (11 * a) b T (T * y)) B) T y r := by
  have hm' : b / (11 * a) = 0.00005 := by
    rw [mul_comm (11 : ℝ), ← div_div, hm]
    norm_num
  have hc' : heatScale (5 * K) (11 * a) b = 25 / 11 * heatScale K a b := by
    unfold heatScale
    field_simp
    ring
  rw [scaled_heat_eq _ ha hb ht hy hA, scaled_heat_eq _ (by positivity) hb ht hy hB,
    hm, hm', hc', boronExchange, ← hc]
  ring

end ClassicalMechanics.DirectConverter
