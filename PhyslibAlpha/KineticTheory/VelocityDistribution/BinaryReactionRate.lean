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
* `binaryReactionRate_le_of_two_speeds` uses only comparisons at pairs of relative speeds.

## iii. Table of contents

- A. Binary encounters
- B. Relative motion and pressure
- C. Reaction rate bounds
- D. Two-speed tests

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

private lemma integrable_affine_relative_sq (hf : Integrable f) (hg : Integrable g)
    (hf₂ : Integrable fun v => ‖v‖ ^ 2 * f v) (hg₂ : Integrable fun v => ‖v‖ ^ 2 * g v)
    (a b : ℝ) :
    Integrable fun p : V × V => (a + b * ‖p.1 - p.2‖ ^ 2) * (f p.1 * g p.2) := by
  simp only [add_mul, mul_assoc]
  exact ((hf.mul_prod hg).const_mul a).add
    ((integrable_relative_sq hf hg hf₂ hg₂).const_mul b)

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
  have hi := integrable_affine_relative_sq hf hg hf₂ hg₂ a b
  exact integral_mono hK hi fun p =>
    mul_le_mul_of_nonneg_right (h _ (sq_nonneg _)) (mul_nonneg (pf p.1) (pg p.2))

/-!

## D. Two-speed tests

Let M be the mean squared relative speed. Interpolation between any two squared
speeds bracketing M gives a test of a proposed bound c on the average kernel.
A line through (M, c) dominates the whole kernel exactly when every such test passes
and the kernel at M is at most c. A failed test alone does not show that the pair
is realizable by independent velocity distributions with prescribed moments.

-/

/-- A line dominating the encounter kernel at all squared speeds exists exactly when
its proposed value at M bounds every two-speed interpolation at M. -/
lemma exists_affine_majorant_iff {M c : ℝ} (hM : 0 < M) (K : ℝ → ℝ) :
    (∃ b : ℝ, ∀ s, 0 ≤ s → K s ≤ c + b * (s - M)) ↔
      K M ≤ c ∧ ∀ s t, 0 ≤ s → s < M → M < t →
        (t - M) * (K s - c) + (M - s) * (K t - c) ≤ 0 := by
  constructor
  · rintro ⟨b, h⟩
    refine ⟨by simpa using h M hM.le, ?_⟩
    intro s t hs hl hr
    have l := mul_le_mul_of_nonneg_left (h s hs) (sub_nonneg.mpr hr.le)
    have r := mul_le_mul_of_nonneg_left (h t (hM.trans hr).le) (sub_nonneg.mpr hl.le)
    linarith only [l, r]
  rintro ⟨hc, h⟩
  let S : Set ℝ := {r | ∃ t, M < t ∧ (K t - c) / (t - M) = r}
  have hn : S.Nonempty := ⟨_, M + 1, by linarith, rfl⟩
  have ub : ∀ s, 0 ≤ s → s < M → ∀ r ∈ S, r ≤ (c - K s) / (M - s) := by
    rintro s hs hl _ ⟨t, hr, rfl⟩
    apply (div_le_div_iff₀ (sub_pos.mpr hr) (sub_pos.mpr hl)).mpr
    linarith only [h s t hs hl hr]
  have hb : BddAbove S := ⟨_, ub 0 le_rfl hM⟩
  refine ⟨sSup S, fun s hs => ?_⟩
  rcases lt_trichotomy s M with hl | he | hr
  · have hle := (le_div_iff₀ (sub_pos.mpr hl)).mp (csSup_le hn (ub s hs hl))
    linarith only [hle]
  · simpa [he] using hc
  · have hle := (div_le_iff₀ (sub_pos.mpr hr)).mp (le_csSup hb ⟨s, hr, rfl⟩)
    linarith only [hle]

/-- A measurable nonnegative encounter kernel below an affine envelope gives a
finite reaction rate for populations with finite second moments. -/
lemma integrable_binaryReactionRate_of_le (hf : Integrable f) (hg : Integrable g)
    (hf₂ : Integrable fun v => ‖v‖ ^ 2 * f v) (hg₂ : Integrable fun v => ‖v‖ ^ 2 * g v)
    (pf : ∀ v, 0 ≤ f v) (pg : ∀ v, 0 ≤ g v)
    {K : ℝ → ℝ} (hK : Measurable K) (pk : ∀ s, 0 ≤ s → 0 ≤ K s)
    {a b : ℝ} (h : ∀ s, 0 ≤ s → K s ≤ a + b * s) :
    Integrable fun p : V × V => K (‖p.1 - p.2‖ ^ 2) * (f p.1 * g p.2) := by
  have hi := integrable_affine_relative_sq hf hg hf₂ hg₂ a b
  have hm : Measurable fun p : V × V => K (‖p.1 - p.2‖ ^ 2) :=
    hK.comp ((continuous_fst.sub continuous_snd).norm.pow 2).measurable
  refine hi.mono_nonneg (hm.aestronglyMeasurable.mul (hf.mul_prod hg).aestronglyMeasurable)
    (ae_of_all _ fun p => ?_) (ae_of_all _ fun p => ?_)
  · exact mul_nonneg (pk _ (sq_nonneg _)) (mul_nonneg (pf p.1) (pg p.2))
  · exact mul_le_mul_of_nonneg_right (h _ (sq_nonneg _)) (mul_nonneg (pf p.1) (pg p.2))

/-- A two-speed test at the mean fixed by the measured pressures and drift bounds
the total rate without assuming integrability of the reaction kernel in advance. -/
lemma binaryReactionRate_le_of_two_speeds (hf : Integrable f) (hg : Integrable g)
    (hf₂ : Integrable fun v => ‖v‖ ^ 2 * f v) (hg₂ : Integrable fun v => ‖v‖ ^ 2 * g v)
    (nf : density f ≠ 0) (ng : density g ≠ 0) (pf : ∀ v, 0 ≤ f v) (pg : ∀ v, 0 ≤ g v)
    {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {K : ℝ → ℝ} (hK : Measurable K) (pk : ∀ s, 0 ≤ s → 0 ≤ K s)
    {M c : ℝ} (hM : 0 < M)
    (mean : density f * density g * M =
      density f * density g * ‖meanVelocity f - meanVelocity g‖ ^ 2 +
        3 * (density g * (pressure f m₁ / m₁) + density f * (pressure g m₂ / m₂)))
    (hc : K M ≤ c) (ht : ∀ s t, 0 ≤ s → s < M → M < t →
      (t - M) * (K s - c) + (M - s) * (K t - c) ≤ 0) :
    binaryReactionRate f g K ≤ c * (density f * density g) := by
  obtain ⟨b, h⟩ := (exists_affine_majorant_iff hM K).mpr ⟨hc, ht⟩
  have he : ∀ s, 0 ≤ s → K s ≤ c - b * M + b * s := by
    intro s hs
    linarith only [h s hs]
  have hi := integrable_binaryReactionRate_of_le hf hg hf₂ hg₂ pf pg hK pk he
  have hr := binaryReactionRate_le hf hg hf₂ hg₂ nf ng pf pg hm₁ hm₂ hi he
  rw [← mean] at hr
  linarith only [hr]

end KineticTheory.VelocityDistribution
