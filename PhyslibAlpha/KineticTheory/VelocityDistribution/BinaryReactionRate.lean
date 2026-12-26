/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.KineticTheory.VelocityDistribution.Moments
import Mathlib.MeasureTheory.Integral.Prod

/-!

# Reaction rates for two velocity distributions

Bound the rate of binary encounters from densities, relative drift and scalar pressures.

## i. Overview

Two distinct species are sampled independently at the same position and time. The kernel
takes the squared relative speed as input. For a cross section depending on speed, its value
at squared speed s is the cross section at √s times √s. Its units are volume per time.
The affine slope has units of volume per time divided by squared speed.
Each pair is counted once.

An affine upper bound on this kernel gives a rate bound even when neither population is
Maxwellian or isotropic. The exact contribution of drift depends on the difference of the
two mean velocities. The pressure terms use unit mass to express velocity variance.
For particle mass m > 0, divide the measured pressure by m to obtain this term.
The product assumption excludes correlations between the incoming particles.

## ii. Key results

In the namespace `KineticTheory.VelocityDistribution`,

* `binaryReactionRate_sq` separates the squared speed moment into drift and thermal terms.
* `binaryReactionRate_le` bounds a reaction rate by the same observable moments.

## iii. Table of contents

* A. Binary encounters
* B. Relative motion and pressure
* C. Reaction rate bounds

## iv. References

The calculation uses the definitions and moment identities of
`PhyslibAlpha.KineticTheory.VelocityDistribution.Moments`.
-/

@[expose] public section

namespace KineticTheory.VelocityDistribution

open MeasureTheory

local notation "V" => EuclideanSpace ℝ (Fin 3)

variable (f g : VelocityDistribution)

/-!

## A. Binary encounters

-/

/-- Rate per unit volume for independent species, with kernel evaluated at squared
relative speed. The distributions carry number density and need no normalization. -/
noncomputable def binaryReactionRate (K : ℝ → ℝ) : ℝ :=
  ∫ p : V × V, K (‖p.1 - p.2‖ ^ 2) * (f p.1 * g p.2)

variable {f g}

private lemma relative_component_eq (f g : VelocityDistribution) (i : Fin 3) :
    (fun p : V × V => (p.1 i - p.2 i) ^ 2 * (f p.1 * g p.2)) =
      fun p => p.1 i * p.1 i * f p.1 * g p.2 + f p.1 * (p.2 i * p.2 i * g p.2) -
        2 * (p.1 i * f p.1 * (p.2 i * g p.2)) := by funext p; ring

/-- For one component, the square splits into three integrable products. -/
lemma integrable_relative_component (hf : Integrable f) (hg : Integrable g)
    (hf₂ : Integrable fun v => ‖v‖ ^ 2 * f v) (hg₂ : Integrable fun v => ‖v‖ ^ 2 * g v)
    (i : Fin 3) :
    Integrable fun p : V × V => (p.1 i - p.2 i) ^ 2 * (f p.1 * g p.2) := by
  have l := (integrable_apply_mul_apply_mul hf hf₂ i i).mul_prod hg
  have r := hf.mul_prod (integrable_apply_mul_apply_mul hg hg₂ i i)
  have c := (integrable_apply_mul hf hf₂ i).mul_prod (integrable_apply_mul hg hg₂ i)
  rw [relative_component_eq]
  exact (l.fun_add r).sub (c.const_mul 2)

/-!

## B. Relative motion and pressure

-/

/-- A single component of the relative velocity probes the matching diagonal entries
of the two pressure tensors. -/
lemma integral_relative_component (hf : Integrable f) (hg : Integrable g)
    (hf₂ : Integrable fun v => ‖v‖ ^ 2 * f v) (hg₂ : Integrable fun v => ‖v‖ ^ 2 * g v)
    (nf : density f ≠ 0) (ng : density g ≠ 0) (i : Fin 3) :
    (∫ p : V × V, (p.1 i - p.2 i) ^ 2 * (f p.1 * g p.2)) =
      density f * density g * (meanVelocity f i - meanVelocity g i) ^ 2 +
      density g * pressureTensor f 1 i i + density f * pressureTensor g 1 i i := by
  have l := (integrable_apply_mul_apply_mul hf hf₂ i i).mul_prod hg
  have r := hf.mul_prod (integrable_apply_mul_apply_mul hg hg₂ i i)
  have c := (integrable_apply_mul hf hf₂ i).mul_prod (integrable_apply_mul hg hg₂ i)
  have a := momentumFlux_eq 1 hf hf₂ nf i i
  have b := momentumFlux_eq 1 hg hg₂ ng i i
  simp only [momentumFlux_apply, one_mul] at a b
  rw [relative_component_eq, Measure.volume_eq_prod, integral_sub (l.fun_add r) (c.const_mul 2),
    integral_add l r, integral_const_mul]
  rw [integral_prod_mul (fun v => v i * v i * f v) g,
    integral_prod_mul f (fun v => v i * v i * g v),
    integral_prod_mul (fun v => v i * f v) (fun v => v i * g v)]
  rw [a, b, integral_apply_mul nf, integral_apply_mul ng, integral_eq_density,
    integral_eq_density]
  ring

/-- The second moment of relative speed for independent populations, including drift. -/
lemma binaryReactionRate_sq (hf : Integrable f) (hg : Integrable g)
    (hf₂ : Integrable fun v => ‖v‖ ^ 2 * f v) (hg₂ : Integrable fun v => ‖v‖ ^ 2 * g v)
    (nf : density f ≠ 0) (ng : density g ≠ 0) :
    binaryReactionRate f g (fun s => s) =
      density f * density g * ‖meanVelocity f - meanVelocity g‖ ^ 2 +
      3 * (density g * pressure f 1 + density f * pressure g 1) := by
  have h := integrable_relative_component hf hg hf₂ hg₂
  simp only [binaryReactionRate, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, PiLp.sub_apply,
    add_mul, pressure, Matrix.trace_fin_three]
  rw [integral_add ((h 0).fun_add (h 1)) (h 2), integral_add (h 0) (h 1)]
  simp only [integral_relative_component hf hg hf₂ hg₂ nf ng]
  ring

/-!

## C. Reaction rate bounds

-/

/-- Integrability of the squared relative speed under independent sampling. -/
lemma integrable_relative_sq (hf : Integrable f) (hg : Integrable g)
    (hf₂ : Integrable fun v => ‖v‖ ^ 2 * f v) (hg₂ : Integrable fun v => ‖v‖ ^ 2 * g v) :
    Integrable fun p : V × V => ‖p.1 - p.2‖ ^ 2 * (f p.1 * g p.2) := by
  have h := integrable_relative_component hf hg hf₂ hg₂
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, PiLp.sub_apply, add_mul]
  exact ((h 0).fun_add (h 1)).add (h 2)

/-- An affine kernel attains the moment bound exactly. -/
lemma binaryReactionRate_affine (hf : Integrable f) (hg : Integrable g)
    (hf₂ : Integrable fun v => ‖v‖ ^ 2 * f v) (hg₂ : Integrable fun v => ‖v‖ ^ 2 * g v)
    (a b : ℝ) :
    binaryReactionRate f g (fun s => a + b * s) =
      a * (density f * density g) + b * binaryReactionRate f g (fun s => s) := by
  have h := integrable_relative_sq hf hg hf₂ hg₂
  unfold binaryReactionRate
  simp only [add_mul, mul_assoc]
  rw [Measure.volume_eq_prod, integral_add ((hf.mul_prod hg).const_mul a) (h.const_mul b),
    integral_const_mul, integral_const_mul, integral_prod_mul f g]
  rfl

/-- Dividing the pressure by particle mass gives the pressure evaluated at unit mass. -/
lemma pressure_div_mass (hf : Integrable f) (hf₂ : Integrable fun v => ‖v‖ ^ 2 * f v)
    {m : ℝ} (hm : 0 < m) : pressure f m / m = pressure f 1 := by
  rw [pressure_eq_integral m hf hf₂, pressure_eq_integral 1 hf hf₂]
  apply (div_eq_iff hm.ne').mpr
  ring

/-- An affine upper envelope on the nonnegative squared speeds bounds the binary
reaction rate in terms of the densities, relative drift and measured pressures. -/
lemma binaryReactionRate_le (hf : Integrable f) (hg : Integrable g)
    (hf₂ : Integrable fun v => ‖v‖ ^ 2 * f v) (hg₂ : Integrable fun v => ‖v‖ ^ 2 * g v)
    (nf : density f ≠ 0) (ng : density g ≠ 0) (pf : ∀ v, 0 ≤ f v) (pg : ∀ v, 0 ≤ g v)
    {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {K : ℝ → ℝ} (hK : Integrable fun p : V × V => K (‖p.1 - p.2‖ ^ 2) * (f p.1 * g p.2))
    {a b : ℝ} (h : ∀ s, 0 ≤ s → K s ≤ a + b * s) :
    binaryReactionRate f g K ≤ a * (density f * density g) +
      b * (density f * density g * ‖meanVelocity f - meanVelocity g‖ ^ 2 +
        3 * (density g * (pressure f m₁ / m₁) + density f * (pressure g m₂ / m₂))) := by
  rw [pressure_div_mass hf hf₂ hm₁, pressure_div_mass hg hg₂ hm₂,
    ← binaryReactionRate_sq hf hg hf₂ hg₂ nf ng, ← binaryReactionRate_affine hf hg hf₂ hg₂]
  have hi : Integrable fun p : V × V => (a + b * ‖p.1 - p.2‖ ^ 2) * (f p.1 * g p.2) := by
    simp only [add_mul, mul_assoc]
    exact ((hf.mul_prod hg).const_mul a).add
      ((integrable_relative_sq hf hg hf₂ hg₂).const_mul b)
  exact integral_mono hK hi fun p =>
    mul_le_mul_of_nonneg_right (h _ (sq_nonneg _)) (mul_nonneg (pf p.1) (pg p.2))

end KineticTheory.VelocityDistribution
