/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

/-!

# Magnetic flux through a material surface

Flux transport along a fluid trajectory in three Cartesian coordinates.

## i. Overview

Let `L` be the velocity gradient seen by a fluid element. Two material tangents `u`
and `v` evolve by multiplication by `L`. For a divergence-free field the ideal
induction law along the trajectory reads `B' = L B - tr(L) B`. We allow an extra
source `R` in that law and compute exactly how it changes the oriented flux.

We apply the pointwise identity to the two partial derivatives of a moving
parametrization. The label measure is fixed. Only initial integrability is needed.
The tangent evolution and material induction laws are inputs.

## ii. Key results

- `FluidDynamics.MagneticFlux.hasDerivAt_flux` computes the source contribution.
- `FluidDynamics.MagneticFlux.flux_eq_of_ideal` proves conservation in ideal flow.

- `FluidDynamics.MagneticFlux.surfaceFlux_eq` integrates over material labels.

## iii. Table of contents

- A. Material transport
- B. Flux freezing
- C. Moving surfaces

## iv. References

* R. Fitzpatrick,
  [Flux Freezing](https://farside.ph.utexas.edu/teaching/plasma/lectures/node106.html).
  [ref: fitzpatrick_flux_freezing]
-/

@[expose] public noncomputable section

namespace FluidDynamics.MagneticFlux

open Set

/-!

## A. Material transport

-/

/-- Magnetic flux density relative to two ordered surface parameters, the scalar
triple product of the field with the two surface tangents. -/
def flux (B u v : Fin 3 → ℝ) : ℝ :=
  B 0 * (u 1 * v 2 - u 2 * v 1) + B 1 * (u 2 * v 0 - u 0 * v 2) +
    B 2 * (u 0 * v 1 - u 1 * v 0)

/-- Rate of stretching of a material tangent by the velocity gradient `L`. -/
def stretch (L : Fin 3 → Fin 3 → ℝ) (u : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  L i 0 * u 0 + L i 1 * u 1 + L i 2 * u 2

/-- Ideal material rate of the magnetic field, including compression. -/
def inductionRate (L : Fin 3 → Fin 3 → ℝ) (B : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  stretch L B i - (L 0 0 + L 1 1 + L 2 2) * B i

/-- Kinematic cancellation between the field rate and the two tangent rates. -/
lemma flux_inductionRate_add_stretch (L : Fin 3 → Fin 3 → ℝ) (B u v R : Fin 3 → ℝ) :
    flux (inductionRate L B + R) u v + flux B (stretch L u) v +
      flux B u (stretch L v) = flux R u v := by
  simp only [flux, Pi.add_apply, inductionRate, stretch]
  ring

/-!

## B. Flux freezing

-/

variable {B u v : ℝ → Fin 3 → ℝ}

/-- Only the nonideal source contributes to the material derivative of magnetic flux. -/
lemma hasDerivAt_flux {t : ℝ} {L : Fin 3 → Fin 3 → ℝ} {R : Fin 3 → ℝ}
    (hB : ∀ i, HasDerivAt (fun s => B s i) (inductionRate L (B t) i + R i) t)
    (hu : ∀ i, HasDerivAt (fun s => u s i) (stretch L (u t) i) t)
    (hv : ∀ i, HasDerivAt (fun s => v s i) (stretch L (v t) i) t) :
    HasDerivAt (fun s => flux (B s) (u s) (v s)) (flux R (u t) (v t)) t := by
  have area (i j : Fin 3) := ((hu i).mul (hv j)).sub ((hu j).mul (hv i))
  have h := (((hB 0).mul (area 1 2)).add ((hB 1).mul (area 2 0))).add
    ((hB 2).mul (area 0 1))
  refine h.congr_deriv ?_
  rw [← flux_inductionRate_add_stretch L (B t) (u t) (v t) R]
  simp only [flux, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  ring

/-- Along an ideal material trajectory the oriented flux density stays constant,
even for compressible motion and time-dependent shear. -/
lemma flux_eq_of_ideal {a b : ℝ} (hab : a ≤ b) (L : ℝ → Fin 3 → Fin 3 → ℝ)
    (hB : ∀ t ∈ Icc a b, ∀ i, HasDerivAt (fun s => B s i) (inductionRate (L t) (B t) i) t)
    (hu : ∀ t ∈ Icc a b, ∀ i, HasDerivAt (fun s => u s i) (stretch (L t) (u t) i) t)
    (hv : ∀ t ∈ Icc a b, ∀ i, HasDerivAt (fun s => v s i) (stretch (L t) (v t) i) t) :
    flux (B b) (u b) (v b) = flux (B a) (u a) (v a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · rfl
  have hz (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun s => flux (B s) (u s) (v s)) 0 t := by
    have h := hasDerivAt_flux (R := 0) (L := L t) (B := B) (u := u) (v := v)
      (fun i => by simpa using hB t ht i) (hu t ht) (hv t ht)
    simpa [flux] using h
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun s => flux (B s) (u s) (v s))
    (fun _ => 0) hlt (fun t ht => (hz t ht).continuousAt.continuousWithinAt)
    (fun t ht => hz t (Ioo_subset_Icc_self ht))
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hlt.ne'))

/-!

## C. Moving surfaces

-/

open MeasureTheory

/-- First coordinate tangent to a moving parametrized surface. -/
def tangentOne (X : ℝ → ℝ × ℝ → Fin 3 → ℝ) (t : ℝ) (p : ℝ × ℝ) (i : Fin 3) : ℝ :=
  deriv (fun x => X t (x, p.2) i) p.1

/-- Second coordinate tangent to a moving parametrized surface. -/
def tangentTwo (X : ℝ → ℝ × ℝ → Fin 3 → ℝ) (t : ℝ) (p : ℝ × ℝ) (i : Fin 3) : ℝ :=
  deriv (fun y => X t (p.1, y) i) p.2

/-- Pullback of the magnetic flux to the label plane of the surface. -/
def surfaceDensity (X : ℝ → ℝ × ℝ → Fin 3 → ℝ) (H : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  flux (H t (X t p)) (tangentOne X t p) (tangentTwo X t p)

/-- Conservation of total oriented flux. Take the measure to be plane area restricted
to the label domain for the usual surface integral. The material equations need only
hold off a fixed null set of labels. -/
lemma surfaceFlux_eq {a b : ℝ} (hab : a ≤ b) (μ : Measure (ℝ × ℝ))
    (X : ℝ → ℝ × ℝ → Fin 3 → ℝ) (H : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (L : ℝ × ℝ → ℝ → Fin 3 → Fin 3 → ℝ)
    (hi : Integrable (surfaceDensity X H a) μ)
    (hm : ∀ᵐ p ∂μ, ∀ t ∈ Icc a b, ∀ i,
      DifferentiableAt ℝ (fun x => X t (x, p.2) i) p.1 ∧
      DifferentiableAt ℝ (fun y => X t (p.1, y) i) p.2 ∧
      HasDerivAt (fun s => H s (X s p) i) (inductionRate (L p t) (H t (X t p)) i) t ∧
      HasDerivAt (fun s => tangentOne X s p i) (stretch (L p t) (tangentOne X t p) i) t ∧
      HasDerivAt (fun s => tangentTwo X s p i) (stretch (L p t) (tangentTwo X t p) i) t) :
    Integrable (surfaceDensity X H b) μ ∧
      (∫ p, surfaceDensity X H b p ∂μ) = ∫ p, surfaceDensity X H a p ∂μ := by
  have he : surfaceDensity X H b =ᵐ[μ] surfaceDensity X H a := by
    filter_upwards [hm] with p hp
    exact flux_eq_of_ideal (B := fun t => H t (X t p)) (u := fun t => tangentOne X t p)
      (v := fun t => tangentTwo X t p) hab (L p) (fun t ht i => (hp t ht i).2.2.1)
      (fun t ht i => (hp t ht i).2.2.2.1) (fun t ht i => (hp t ht i).2.2.2.2)
  exact ⟨hi.congr he.symm, integral_congr_ae he⟩

end FluidDynamics.MagneticFlux
