/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.BoronExchange
public import PhyslibAlpha.KineticTheory.Maxwellian.CoulombExchange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Screened exchange in a proton-boron mixture

Derive two-species ion to electron heat from the screened thermal rates.

## i. Overview

For the thermal rate use the power normalization of BoronRadiation, ion and
electron thermal energies T and S in keV and proton to boron density ratio r.
Assume fully stripped ions with mass ratio 11 and charge ratio 5. Use a rounded
electron to proton mass ratio of 0.00055. The normalized proton heat scale 15
is a model parameter. The positive unit conversion C takes a rate in energy
volume per time to the rate units of BoronRadiation before division by √T.
We assume the converted proton prefactor is 15. Each ion species can
have its own speed-dependent screening.

## ii. Key results

- `scaled_heat_eq` separates the temperature and mass ratios.
- `boron_exchange_eq` sums the screened heat rates with charge neutrality.

## iii. Table of contents

- A. Thermal exchange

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

open Real KineticTheory

/-!

## A. Thermal exchange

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
