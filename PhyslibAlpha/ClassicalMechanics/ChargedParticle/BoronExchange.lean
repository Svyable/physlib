/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.BoronRadiation
public import PhyslibAlpha.KineticTheory.Maxwellian.HeatExchange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# A two-temperature proton-boron power budget

A closed power circuit puts an upper bound on the collision moment compatible with export.

## i. Overview

Split charged fusion power P between direct ion heating, electron heating and a
converter of efficiency η. Two electric heaters can return part of the converter
output to the plasma. No watt can be allocated twice. In the ideal routing model
we may choose any nonnegative split, discard surplus heat and throttle the converter.
A restricted device can use the necessary conditions without assuming an arbitrary
split is realizable.

Let Q be heat flowing from ions to electrons. For ion loss I and total electron
loss E the required deposits are I + Q and E - Q, clipped below at zero. When
I + Q is nonnegative the minimum total deposit is I + max Q E. This separates
a constraint on interspecies transfer from the overall energy balance.

Use the proton-boron normalization of `BoronRadiation`. Choose energy units so
that kB times absolute temperature is in keV. Scale the collision measure to
give directed heat in the same power units as the normalized fusion and loss
terms. Use two independent collision measures and a common drift. Charge
neutrality fixes the electron number density at (r + 5) times the boron density.
No particular Coulomb collision rate is assumed. The bound is conditional on
the fit allowance and the optically thin radiation law.

## ii. Key results

- `heater_cost_iff` eliminates both electric heater controls for a fixed split.
- `alpha_export_iff` optimizes over all splits with a matching construction.
- `collision_scale_iff` proves invariance under joint power and measure scaling.
- `boron_export_requires_cooling` rules out export with insufficient cooling.
- `boron_activity_ceiling` bounds the weighted energy exchange moment.

## iii. Table of contents

- A. Recirculating electric power
- B. Optimal allocation
- C. Kinetic obstruction

## iv. References

* S. Atzeni and J. Meyer-ter-Vehn, The Physics of Inertial Fusion, equations
  (1.62) to (1.65), table 1.3, page 19. [ref: atzeni_2004_inertial_fusion]
* S. E. Wurzel and S. C. Hsu, Progress toward fusion energy breakeven and gain
  as measured against the Lawson criterion, [Appendix D](https://arxiv.org/pdf/2105.10954#page=21),
  equations D1 to D3. [ref: wurzel_hsu_lawson]
* B. Grec, Contributions to the modelling of multispecies or multiphasic fluid flows
  in asymptotic regimes, chapter 2, equations (2.3) and (2.4) on
  [binary collisions](https://helios2.mi.parisdescartes.fr/~bgrec/HDR-BGrec.pdf#page=18).
  [ref: grec_2025_mixtures]
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.DirectConverter

open KineticTheory KineticTheory.VelocityDistribution MeasureTheory

/-!

## A. Recirculating electric power

-/

/-- Ion and electron heat deficits x and y after direct deposition, heater
efficiencies α and β, and electricity B available before the heaters. -/
def HeaterExport (x y α β B : ℝ) : Prop :=
  ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ x ≤ α * A ∧ y ≤ β * C ∧ A + C < B

/-- The exact minimum draw is attained by heating only deficient species. -/
lemma heater_cost_iff {α β : ℝ} (ha : 0 < α) (hb : 0 < β) (x y B : ℝ) :
    HeaterExport x y α β B ↔ max 0 (x / α) + max 0 (y / β) < B := by
  constructor
  · rintro ⟨A, C, hA, hC, hx, hy, h⟩
    exact lt_of_le_of_lt (add_le_add (max_le hA ((div_le_iff₀ ha).mpr (by linarith)))
      (max_le hC ((div_le_iff₀ hb).mpr (by linarith)))) h
  · intro h
    refine ⟨_, _, le_max_left _ _, le_max_left _ _, ?_, ?_, h⟩
    · rw [mul_comm]
      exact (div_le_iff₀ ha).mp (le_max_right _ _)
    · rw [mul_comm]
      exact (div_le_iff₀ hb).mp (le_max_right _ _)

/-- A split of alpha power P covers net heat requirements X and Y, supplies
a fixed load L and leaves strictly positive export. -/
def AlphaExport (P X Y η α β L : ℝ) : Prop :=
  ∃ i e d : ℝ, 0 ≤ i ∧ 0 ≤ e ∧ 0 ≤ d ∧ i + e + d ≤ P ∧
    HeaterExport (X - i) (Y - e) α β (η * d - L)

/-!

## B. Optimal allocation

-/

/-- Each reheated watt incurs its own round-trip loss. -/
lemma recycling_penalty {P X Y η α β L i e d A C : ℝ}
    (hη : 0 ≤ η) (ha : 0 ≤ α) (hb : 0 ≤ β) (hi : 0 ≤ i) (he : 0 ≤ e)
    (hp : i + e + d ≤ P) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hx : X - i ≤ α * A) (hy : Y - e ≤ β * C) (h : A + C < η * d - L) :
    L + (1 - η * α) * A + (1 - η * β) * C < η * (P - max 0 X - max 0 Y) := by
  have hu : max 0 X ≤ i + α * A := max_le (by positivity) (by linarith)
  have hv : max 0 Y ≤ e + β * C := max_le (by positivity) (by linarith)
  have hw : d - α * A - β * C ≤ P - max 0 X - max 0 Y := by linarith
  linarith only [h, mul_le_mul_of_nonneg_left hw hη]

/-- With unrestricted direct deposition, a split without recycling attains
the best budget. The conversion efficiency is positive and at most one. -/
lemma alpha_export_iff {P X Y η α β L : ℝ} (hη : 0 < η) (hη' : η ≤ 1)
    (ha : α ∈ Set.Icc (0 : ℝ) 1) (hb : β ∈ Set.Icc (0 : ℝ) 1) (hl : 0 ≤ L) :
    AlphaExport P X Y η α β L ↔ max 0 X + max 0 Y + L / η < P := by
  constructor
  · rintro ⟨i, e, d, hi, he, _, hp, A, C, hA, hC, hx, hy, h⟩
    have hu := recycling_penalty hη.le ha.1 hb.1 hi he hp hA hC hx hy h
    have hv : η * α ≤ 1 := (mul_le_of_le_one_left ha.1 hη').trans ha.2
    have hw : η * β ≤ 1 := (mul_le_of_le_one_left hb.1 hη').trans hb.2
    suffices L / η < P - max 0 X - max 0 Y by linarith
    rw [div_lt_iff₀ hη]
    linarith only [hu, mul_nonneg (sub_nonneg.mpr hv) hA, mul_nonneg (sub_nonneg.mpr hw) hC]
  · intro h
    have h₀ := div_nonneg hl hη.le
    have hd : 0 < P - max 0 X - max 0 Y := by linarith
    refine ⟨max 0 X, max 0 Y, P - max 0 X - max 0 Y, le_max_left _ _, le_max_left _ _,
      hd.le, by linarith, 0, 0, le_rfl, le_rfl, ?_, ?_, ?_⟩
    · rw [mul_zero]
      exact sub_nonpos.mpr (le_max_right _ _)
    · rw [mul_zero]
      exact sub_nonpos.mpr (le_max_right _ _)
    · have hu := (div_lt_iff₀ hη).mp
        (show L / η < P - max 0 X - max 0 Y by linarith)
      linarith

lemma alpha_budget {P I E Q η α β L : ℝ} (hη : 0 < η) (hη' : η ≤ 1)
    (ha : α ∈ Set.Icc (0 : ℝ) 1) (hb : β ∈ Set.Icc (0 : ℝ) 1) (hl : 0 ≤ L)
    (h : AlphaExport P (I + Q) (E - Q) η α β L) :
    E < P - I - L / η ∧ Q < P - I - L / η := by
  have hp := (alpha_export_iff hη hη' ha hb hl).mp h
  have hi := le_max_right (0 : ℝ) (I + Q)
  constructor
  · linarith only [hp, hi, le_max_right (0 : ℝ) (E - Q)]
  · linarith only [hp, hi, le_max_left (0 : ℝ) (E - Q)]

/-- In the hot-ion regime the two independent requirements are an overall
energy budget and an upper bound on energy transferred to electrons. -/
lemma two_temperature_export_iff {P I E Q η α β L : ℝ} (hη : 0 < η) (hη' : η ≤ 1)
    (ha : α ∈ Set.Icc (0 : ℝ) 1) (hb : β ∈ Set.Icc (0 : ℝ) 1) (hl : 0 ≤ L)
    (hi : 0 ≤ I + Q) :
    AlphaExport P (I + Q) (E - Q) η α β L ↔
      E < P - I - L / η ∧ Q < P - I - L / η := by
  refine ⟨alpha_budget hη hη' ha hb hl, ?_⟩
  rintro ⟨he, hq⟩
  rw [alpha_export_iff hη hη' ha hb hl, max_eq_right hi]
  rcases le_total E Q with h | h
  · rw [max_eq_left (sub_nonpos.mpr h)]
    linarith
  · rw [max_eq_right (sub_nonneg.mpr h)]
    linarith

/-- Changing the common power unit preserves the optimized export condition. -/
lemma alpha_export_scale_iff {P X Y η α β L c : ℝ} (hη : 0 < η) (hη' : η ≤ 1)
    (ha : α ∈ Set.Icc (0 : ℝ) 1) (hb : β ∈ Set.Icc (0 : ℝ) 1) (hl : 0 ≤ L)
    (hc : 0 < c) :
    AlphaExport (c * P) (c * X) (c * Y) η α β (c * L) ↔ AlphaExport P X Y η α β L := by
  rw [alpha_export_iff hη hη' ha hb (mul_nonneg hc.le hl), alpha_export_iff hη hη' ha hb hl]
  conv_rhs => rw [← mul_lt_mul_iff_right₀ hc]
  rw [mul_add, mul_add, mul_max_of_nonneg _ _ hc.le, mul_max_of_nonneg _ _ hc.le,
    mul_zero, mul_div_assoc]

/-!

## C. Kinetic obstruction

-/

/-- Even with ideal freedom to allocate the charged products, every exporting
split requires cold electrons. Here J denotes nonradiative electron losses. -/
lemma boron_export_requires_cooling {T S r q I J Q η α β L : ℝ}
    (ht : T ∈ boronRange) (hs : S ≤ 511) (hr : 0 < r) (hq : q ≤ 1.02 * boronHeating T)
    (hi : 0 ≤ I) (hj : 0 ≤ J) (hη : 0 < η) (hη' : η ≤ 1)
    (ha : α ∈ Set.Icc (0 : ℝ) 1) (hb : β ∈ Set.Icc (0 : ℝ) 1) (hl : 0 ≤ L)
    (h : AlphaExport (r * q) (I + Q) (boronRadiation T S r + J - Q) η α β L) :
    S < 0.6 * T := by
  by_contra! hc
  have he := (alpha_budget hη hη' ha hb hl h).1
  linarith only [he, hi, hj, div_nonneg hl hη.le, boron_radiation_gap ht hc hs hr hq]

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Event" => (V × V) × (V × V)

/-- Apply a common scale to both collision measures, charged power P,
ion loss I, total electron loss E and fixed electric load L. In particular
the same result holds upon dividing by any positive normalization factor. -/
lemma collision_scale_iff {P I E η α β L c : ℝ} (hη : 0 < η) (hη' : η ≤ 1)
    (ha : α ∈ Set.Icc (0 : ℝ) 1) (hb : β ∈ Set.Icc (0 : ℝ) 1) (hl : 0 ≤ L)
    (hc : 0 < c) (f g : Event → ℝ) (μ ν : Measure Event) :
    AlphaExport (c * P) (c * I +
        ((∫ p, f p ∂(ENNReal.ofReal c • μ)) + ∫ p, g p ∂(ENNReal.ofReal c • ν)))
      (c * E - ((∫ p, f p ∂(ENNReal.ofReal c • μ)) + ∫ p, g p ∂(ENNReal.ofReal c • ν)))
      η α β (c * L) ↔
    AlphaExport P (I + ((∫ p, f p ∂μ) + ∫ p, g p ∂ν))
      (E - ((∫ p, f p ∂μ) + ∫ p, g p ∂ν)) η α β L := by
  simp only [integral_smul_measure, ENNReal.toReal_ofReal hc.le, smul_eq_mul,
    ← mul_add, ← mul_sub]
  exact alpha_export_scale_iff hη hη' ha hb hl hc

variable {a b n m : ℝ} {u : V} {μ : Measure Event} {kB : BoltzmannConstant}
  {T S : Temperature}

local notation "F₁" => maxwellian a kB T n u
local notation "F₂" => maxwellian b kB S m u

/-- Cool electrons imply a lower bound on the heat flux proportional to the
second moment, without an externally supplied heat exchange coefficient. -/
lemma cold_exchange_bound (ha : 0 < a) (hb : 0 < b) (hT : 0 < (T : ℝ))
    (hS : 0 < (S : ℝ)) (hn : 0 < n) (hm : 0 < m)
    (hcold : (kB : ℝ) * S < 0.6 * ((kB : ℝ) * T))
    (hr : MeasurePreserving Prod.swap μ μ)
    (hc : ∀ᵐ p ∂μ, ConservesPairEnergy a b u p.1 p.2)
    (hi : Integrable (directedHeat a u F₁ F₂) μ)
    (hj : Integrable (exchangeActivity a u F₁ F₂) μ) :
    (∫ p, exchangeActivity a u F₁ F₂ p ∂μ) ≤
      3 * ((kB : ℝ) * T) * ∫ p, directedHeat a u F₁ F₂ p ∂μ := by
  have hk := kB.val_pos
  have hst : (S : ℝ) < T := by
    refine lt_of_mul_lt_mul_left ?_ hk.le
    linarith only [hcold, mul_pos hk hT]
  have hratio : (S : ℝ) < 0.6 * (T : ℝ) := by
    refine lt_of_mul_lt_mul_left ?_ hk.le
    linarith only [hcold]
  have hgap : 2 ≤ 3 * ((kB : ℝ) * T) * ((S.β kB : ℝ) - T.β kB) := by
    rw [Temperature.β_toReal, Temperature.β_toReal]
    field_simp
    linarith only [hratio]
  have hpos : 0 ≤ ∫ p, exchangeActivity a u F₁ F₂ p ∂μ := by
    apply integral_nonneg
    intro p
    exact mul_nonneg (sq_nonneg _) (le_min
      (maxwellian_pairWeight_pos ha hb hT hS hn hm _).le
      (maxwellian_pairWeight_pos ha hb hT hS hn hm _).le)
  have hflux := heatExchange_lower ha hb hT hS hn hm hst hr hc hi hj
  linarith only [mul_le_mul_of_nonneg_right hgap hpos,
    mul_le_mul_of_nonneg_left hflux (mul_nonneg hk.le hT.le)]

/-- A reversible channel that conserves pair energy and has finite heat and
weighted second moment. The collision measure excludes both incoming densities. -/
def ExchangeChannel (a b : ℝ) (u : V) (f g : VelocityDistribution) (μ : Measure Event) : Prop :=
  MeasurePreserving Prod.swap μ μ ∧ (∀ᵐ p ∂μ, ConservesPairEnergy a b u p.1 p.2) ∧
    Integrable (directedHeat a u f g) μ ∧ Integrable (exchangeActivity a u f g) μ

variable {aP aB r : ℝ} {μP μB : Measure Event}

local notation "Fp" => maxwellian aP kB T (r * n) u
local notation "Fb" => maxwellian aB kB T n u
local notation "Fe" => maxwellian b kB S ((r + 5) * n) u

/-- Both ion species have the same temperature. They exchange heat with the
same electron population through two possibly different collision measures.
Export imposes a strict joint ceiling on their weighted second moments.
Here n is the boron number density and r is the proton to boron number ratio. -/
lemma boron_activity_ceiling {q I J η α β L : ℝ}
    (hp : 0 < aP) (hb : 0 < aB) (he : 0 < b) (hn : 0 < n)
    (ht : (kB : ℝ) * T ∈ boronRange) (hS : 0 < (S : ℝ)) (hs : (kB : ℝ) * S ≤ 511)
    (hr : 0 < r) (hq : q ≤ 1.02 * boronHeating ((kB : ℝ) * T))
    (hI : 0 ≤ I) (hJ : 0 ≤ J) (hη : 0 < η) (hη' : η ≤ 1)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hl : 0 ≤ L)
    (hP : ExchangeChannel aP b u Fp Fe μP) (hB : ExchangeChannel aB b u Fb Fe μB)
    (h : AlphaExport (r * q)
      (I + ((∫ p, directedHeat aP u Fp Fe p ∂μP) + ∫ p, directedHeat aB u Fb Fe p ∂μB))
      (boronRadiation ((kB : ℝ) * T) ((kB : ℝ) * S) r + J -
        ((∫ p, directedHeat aP u Fp Fe p ∂μP) + ∫ p, directedHeat aB u Fb Fe p ∂μB)) η α β L) :
    (∫ p, exchangeActivity aP u Fp Fe p ∂μP) + (∫ p, exchangeActivity aB u Fb Fe p ∂μB) <
      3 * ((kB : ℝ) * T) * (r * q - I - L / η) := by
  have hpos : 0 < (kB : ℝ) * T := by linarith [ht.1]
  have hT := pos_of_mul_pos_right hpos kB.val_nonneg
  have hne : 0 < (r + 5) * n := by positivity
  have hcool := boron_export_requires_cooling ht hs hr hq hI hJ hη hη' hα hβ hl h
  obtain ⟨hrp, hcp, hip, hjp⟩ := hP
  obtain ⟨hrb, hcb, hib, hjb⟩ := hB
  have h₁ := cold_exchange_bound hp he hT hS (mul_pos hr hn) hne hcool hrp hcp hip hjp
  have h₂ := cold_exchange_bound hb he hT hS hn hne hcool hrb hcb hib hjb
  have hu := add_le_add h₁ h₂
  rw [← mul_add] at hu
  exact hu.trans_lt (mul_lt_mul_of_pos_left (alpha_budget hη hη' hα hβ hl h).2
    (mul_pos (by norm_num) hpos))

end ClassicalMechanics.DirectConverter
