/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.KineticTheory.Maxwellian.DetailedBalance
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!

# Heat exchange in a reversible collision measure

Heat flows strictly from hot to cold exactly when collisions exchange energy on a non-null set.

## i. Overview

A collision is a pair of velocity pairs, before and after scattering. The measure
on these events includes the collision kernel but excludes the incoming velocity
densities. Reversibility means that interchanging the two pairs preserves the measure.
This formulation allows a measure supported on an energy shell.

For a common drift and unequal temperatures, the lower bound on integrated heat
transfer involves the inverse temperature difference and a weighted second moment
of the energy exchanged. For equal temperatures the net transfer vanishes, even
when individual encounters transfer energy.

## ii. Key results

- `integral_pairedHeat` relates a one-sided flux to the sum for a collision and its reverse.
- `heatExchange_eq_zero_iff` characterizes zero exchange at unequal temperatures.
- `heatExchange_lower` bounds the net transfer using a weighted second moment.
- `heatExchange_equilibrium` proves zero exchange at a common temperature.

## iii. Table of contents

- A. Reversible collision measures
- B. Strict transfer
- C. Quantitative bound and equilibrium

## iv. References

* B. Grec, Contributions to the modelling of multispecies or multiphasic fluid flows
  in asymptotic regimes, chapter 2, equations (2.3) and (2.4) on
  [binary collisions](https://helios2.mi.parisdescartes.fr/~bgrec/HDR-BGrec.pdf#page=18).
  [ref: grec_2025_mixtures]
-/

@[expose] public noncomputable section

namespace KineticTheory

open MeasureTheory VelocityDistribution

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Event" => (V × V) × (V × V)

variable {a b : ℝ} {u : V} {μ : Measure Event} {f g : VelocityDistribution}

/-!

## A. Reversible collision measures

-/

/-- Heat lost by the first species per event, weighted by the incoming population. -/
def directedHeat (a : ℝ) (u : V) (f g : VelocityDistribution) (p : Event) : ℝ :=
  energyTransfer a u p.1 p.2 * pairWeight f g p.1

/-- Contribution from the forward and reverse events together. -/
def pairedHeat (a : ℝ) (u : V) (f g : VelocityDistribution) (p : Event) : ℝ :=
  directedHeat a u f g p + directedHeat a u f g p.swap

/-- Squared energy exchanged, weighted by the less populated direction. -/
def exchangeActivity (a : ℝ) (u : V) (f g : VelocityDistribution) (p : Event) : ℝ :=
  energyTransfer a u p.1 p.2 ^ 2 * min (pairWeight f g p.1) (pairWeight f g p.2)

lemma pairedHeat_eq (a : ℝ) (u : V) (f g : VelocityDistribution) (p : Event) :
    pairedHeat a u f g p =
      energyTransfer a u p.1 p.2 * (pairWeight f g p.1 - pairWeight f g p.2) := by
  simp only [pairedHeat, directedHeat, Prod.fst_swap, Prod.snd_swap, energyTransfer_reverse a u
    p.1 p.2]
  ring

lemma integrable_pairedHeat (hr : MeasurePreserving Prod.swap μ μ)
    (hi : Integrable (directedHeat a u f g) μ) : Integrable (pairedHeat a u f g) μ :=
  hi.add (hr.integrable_comp_of_integrable hi)

lemma integral_pairedHeat (hr : MeasurePreserving Prod.swap μ μ)
    (hi : Integrable (directedHeat a u f g) μ) :
    (∫ p, pairedHeat a u f g p ∂μ) = 2 * ∫ p, directedHeat a u f g p ∂μ := by
  have hs : MeasurePreserving (MeasurableEquiv.prodComm : Event ≃ᵐ Event) μ μ := hr
  have he : (∫ p, (directedHeat a u f g ∘ Prod.swap) p ∂μ) =
      ∫ p, directedHeat a u f g p ∂μ := hs.integral_comp' _
  change (∫ p, directedHeat a u f g p + (directedHeat a u f g ∘ Prod.swap) p ∂μ) = _
  rw [integral_add hi (hr.integrable_comp_of_integrable hi), he, two_mul]

/-!

## B. Strict transfer

-/

variable {T S : Temperature} {n m : ℝ} {kB : BoltzmannConstant}
  (ha : 0 < a) (hb : 0 < b) (hT : 0 < (T : ℝ)) (hS : 0 < (S : ℝ))
  (hn : 0 < n) (hm : 0 < m)

local notation "F₁" => maxwellian a kB T n u
local notation "F₂" => maxwellian b kB S m u

include ha hb hT hS hn hm in
lemma maxwellian_pairWeight_pos (x : V × V) : 0 < pairWeight F₁ F₂ x :=
  mul_pos (maxwellian_pos ha kB hT hn _) (maxwellian_pos hb kB hS hm _)

include ha hb hT hS hn hm in
lemma maxwellian_pairedHeat_lower (hst : (S : ℝ) < T) {p : Event}
    (h : ConservesPairEnergy a b u p.1 p.2) :
    ((S.β kB : ℝ) - T.β kB) * exchangeActivity a u F₁ F₂ p ≤ pairedHeat a u F₁ F₂ p := by
  rw [pairedHeat_eq, exchangeActivity, ← mul_assoc]
  exact paired_heat_bound (maxwellian_pairWeight_pos ha hb hT hS hn hm _).le
    (maxwellian_pairWeight_pos ha hb hT hS hn hm _).le
    (inverseTemperature_gap_pos kB hS hst).le (maxwellian_pair_balance ha hb kB hT hS n m h)

include ha hb hT hS hn hm in
lemma maxwellian_pairedHeat_pos (hst : (S : ℝ) < T) {p : Event}
    (h : ConservesPairEnergy a b u p.1 p.2) (hq : energyTransfer a u p.1 p.2 ≠ 0) :
    0 < pairedHeat a u F₁ F₂ p := by
  apply lt_of_lt_of_le _ (maxwellian_pairedHeat_lower ha hb hT hS hn hm hst h)
  exact mul_pos (inverseTemperature_gap_pos kB hS hst) (mul_pos (sq_pos_of_ne_zero hq)
    (lt_min (maxwellian_pairWeight_pos ha hb hT hS hn hm _)
      (maxwellian_pairWeight_pos ha hb hT hS hn hm _)))

include ha hb hT hS hn hm in
lemma pairedHeat_nonneg_ae (hst : (S : ℝ) < T)
    (hc : ∀ᵐ p ∂μ, ConservesPairEnergy a b u p.1 p.2) :
    0 ≤ᵐ[μ] pairedHeat a u F₁ F₂ := by
  refine hc.mono fun p h => ?_
  by_cases hq : energyTransfer a u p.1 p.2 = 0
  · simp [pairedHeat_eq, hq]
  exact (maxwellian_pairedHeat_pos ha hb hT hS hn hm hst h hq).le

include ha hb hT hS hn hm in
lemma heatExchange_eq_zero_iff (hst : (S : ℝ) < T) (hr : MeasurePreserving Prod.swap μ μ)
    (hc : ∀ᵐ p ∂μ, ConservesPairEnergy a b u p.1 p.2)
    (hi : Integrable (directedHeat a u F₁ F₂) μ) :
    (∫ p, directedHeat a u F₁ F₂ p ∂μ) = 0 ↔
      ∀ᵐ p ∂μ, energyTransfer a u p.1 p.2 = 0 := by
  have hp := pairedHeat_nonneg_ae (kB := kB) ha hb hT hS hn hm hst hc
  constructor
  · intro hz
    have he := (integral_eq_zero_iff_of_nonneg_ae hp (integrable_pairedHeat hr hi)).mp
      (by rw [integral_pairedHeat hr hi, hz, mul_zero])
    refine (hc.and he).mono fun p h => ?_
    by_contra hq
    exact (maxwellian_pairedHeat_pos ha hb hT hS hn hm hst h.1 hq).ne h.2.symm
  · intro hz
    exact integral_eq_zero_of_ae (hz.mono fun p h => by simp [directedHeat, h])

include ha hb hT hS hn hm in
lemma heatExchange_pos_iff (hst : (S : ℝ) < T) (hr : MeasurePreserving Prod.swap μ μ)
    (hc : ∀ᵐ p ∂μ, ConservesPairEnergy a b u p.1 p.2)
    (hi : Integrable (directedHeat a u F₁ F₂) μ) :
    0 < (∫ p, directedHeat a u F₁ F₂ p ∂μ) ↔
      ¬(∀ᵐ p ∂μ, energyTransfer a u p.1 p.2 = 0) := by
  have hp := integral_nonneg_of_ae (pairedHeat_nonneg_ae (kB := kB) ha hb hT hS hn hm hst hc)
  rw [integral_pairedHeat hr hi] at hp
  rw [← heatExchange_eq_zero_iff ha hb hT hS hn hm hst hr hc hi]
  exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne (by linarith) (Ne.symm h)⟩

/-!

## C. Quantitative bound and equilibrium

-/

include ha hb hT hS hn hm in
lemma heatExchange_lower (hst : (S : ℝ) < T) (hr : MeasurePreserving Prod.swap μ μ)
    (hc : ∀ᵐ p ∂μ, ConservesPairEnergy a b u p.1 p.2)
    (hi : Integrable (directedHeat a u F₁ F₂) μ)
    (hj : Integrable (exchangeActivity a u F₁ F₂) μ) :
    ((S.β kB : ℝ) - T.β kB) * (∫ p, exchangeActivity a u F₁ F₂ p ∂μ) ≤
      2 * ∫ p, directedHeat a u F₁ F₂ p ∂μ := by
  rw [← integral_pairedHeat hr hi, ← integral_const_mul]
  exact integral_mono_ae (hj.const_mul _) (integrable_pairedHeat hr hi)
    (hc.mono fun _ h => maxwellian_pairedHeat_lower ha hb hT hS hn hm hst h)

include ha hb hT in
lemma heatExchange_equilibrium (hr : MeasurePreserving Prod.swap μ μ)
    (hc : ∀ᵐ p ∂μ, ConservesPairEnergy a b u p.1 p.2)
    (hi : Integrable (directedHeat a u F₁ (maxwellian b kB T m u)) μ) :
    (∫ p, directedHeat a u F₁ (maxwellian b kB T m u) p ∂μ) = 0 := by
  have hz : (∫ p, pairedHeat a u F₁ (maxwellian b kB T m u) p ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    refine hc.mono fun p h => ?_
    rw [pairedHeat_eq, maxwellian_pair_balance ha hb kB hT hT n m h, sub_self, zero_mul,
      Real.exp_zero, mul_one, sub_self, mul_zero]
    rfl
  rw [integral_pairedHeat hr hi] at hz
  linarith

end KineticTheory
