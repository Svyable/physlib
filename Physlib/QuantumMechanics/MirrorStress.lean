/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.QuantumMechanics.MovingCavity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Work at a moving mirror

Integrate a traceless stress tensor with two travelling components over a moving interval.

## i. Overview

Use light travel time for length. The fixed mirror identifies the two null profiles.
For profile `f`, the stress components are T00 = T11 = density and T01 = T10 = flux.
Momentum crossing a moving boundary is T11 minus velocity times T01. A residual energy
current is retained, including when it has either sign. No equality between stress and
mode energies is assumed except at the two endpoints of the mode application.

## ii. Key results

- `energy_rate` derives the instantaneous rate from the two null endpoints.
- `first_law` integrates the work and residual flux.
- `mode_work` identifies the resulting radiation in the finite mode model.

## iii. Table of contents

- A. Stress and work
- B. Mode energies

## iv. References

- None.
-/

@[expose] public section

namespace QuantumMechanics.DynamicalCasimir.MirrorStress

open intervalIntegral VacuumMixing
noncomputable section

/-!
## A. Stress and work
-/

/-- Energy density and longitudinal stress at position `x`. -/
def density (f : ℝ → ℝ) (t x : ℝ) := f (t - x) + f (t + x)

/-- Rightward energy current. -/
def flux (f : ℝ → ℝ) (t x : ℝ) := f (t - x) - f (t + x)

/-- Integral of the null components between the fixed and moving mirrors. -/
def energy (f L : ℝ → ℝ) (t : ℝ) := ∫ u in t - L t..t + L t, f u

/-- Power supplied to the cavity by the moving wall. -/
def power (f L v : ℝ → ℝ) (t : ℝ) :=
  -v t * (density f t (L t) - v t * flux f t (L t))

/-- Outward energy current after mechanical work has been removed. -/
def residual (f L v : ℝ → ℝ) (t : ℝ) :=
  (1 + v t ^ 2) * flux f t (L t) - 2 * v t * density f t (L t)

variable {f L v : ℝ → ℝ}

/-- The squared Doppler relation makes the residual vanish for perfect reflection. -/
lemma residual_zero (t : ℝ)
    (h : (1 - v t) ^ 2 * f (t - L t) = (1 + v t) ^ 2 * f (t + L t)) :
    residual f L v t = 0 := by
  unfold residual flux density
  linarith only [h]

/-- Differentiate both moving endpoints of the null energy integral. -/
lemma energy_rate (hf : Continuous f) (t : ℝ) (hL : HasDerivAt L (v t) t) :
    HasDerivAt (energy f L) (power f L v t - residual f L v t) t := by
  have h (u : ℝ) := integral_hasDerivAt_right (hf.intervalIntegrable 0 u)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have hd := ((h (t + L t)).comp t ((hasDerivAt_id' t).add hL)).sub
    ((h (t - L t)).comp t ((hasDerivAt_id' t).sub hL))
  convert hd using 1
  · funext x
    exact (integral_interval_sub_left (hf.intervalIntegrable 0 (x + L x))
      (hf.intervalIntegrable 0 (x - L x))).symm
  · unfold power residual density flux
    ring

/-- No global conservation premise is needed for the first law. -/
lemma first_law (hf : Continuous f) (hL : ∀ t, HasDerivAt L (v t) t)
    (hv : Continuous v) (a b : ℝ) :
    energy f L a + (∫ t in a..b, power f L v t) =
      energy f L b + ∫ t in a..b, residual f L v t := by
  have hc : Continuous L := continuous_iff_continuousAt.mpr fun t ↦ (hL t).continuousAt
  have hp : Continuous (power f L v) := by unfold power density flux; fun_prop
  have hr : Continuous (residual f L v) := by unfold residual density flux; fun_prop
  have h := integral_eq_sub_of_hasDerivAt (fun t _ ↦ energy_rate hf t (hL t))
    ((hp.sub hr).intervalIntegrable a b)
  rw [integral_sub (hp.intervalIntegrable a b) (hr.intervalIntegrable a b)] at h
  linarith only [h]

/-!
## B. Mode energies
-/

/-- With the stress integral matched to the initial and final mode energies,
the pressure work pays for radiation, the vacuum shift and the residual current. -/
lemma mode_work {M : Mirror} (D : M.Slice) {N : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {w : Fin N → H} (hw : Orthonormal ℂ w)
    (hf : Continuous f) (hL : ∀ t, HasDerivAt L (v t) t) (hv : Continuous v) (a b : ℝ)
    (hi : energy f L a = vacuumEnergy (fun i : Fin N => Mirror.frequency M.a i))
    (ho : energy f L b = (Mirror.mixing D hw).fieldEnergy (fun i => Mirror.frequency D.b i)) :
    (∫ t in a..b, power f L v t) = (∑ k ∈ Mirror.window N, Mirror.channel D k) +
      (∫ t in a..b, residual f L v t) + (vacuumEnergy (fun i : Fin N => Mirror.frequency D.b i) -
      vacuumEnergy (fun i : Fin N => Mirror.frequency M.a i)) := by
  apply Mirror.budget D hw
  rw [← hi, ← ho]
  exact first_law hf hL hv a b

end
end QuantumMechanics.DynamicalCasimir.MirrorStress
