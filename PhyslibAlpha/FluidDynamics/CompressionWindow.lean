/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.FluidDynamics.AnisotropicWaves
public import PhyslibAlpha.FluidDynamics.DoubleAdiabatic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!

# Stability window under transverse compression

A criterion for the absence of growing shear and compressive modes in the double adiabatic model.

## i. Overview

Use initial density and magnetic field strength as their respective units and initial
isotropic pressure as the pressure unit. Write `M` for the initial ratio of twice the
magnetic pressure to the isotropic pressure. Transverse deformation has zero strain
along the field. The magnetic field and density evolve together by the same factor `r`.

At the final state we test the homogeneous linear dispersion equations at every
angle with nonzero parallel wavenumber. This is a local spectral criterion. It does
not claim stability during a nonstationary evolution or include kinetic effects.

## ii. Key results

- `FluidDynamics.Compression.noGrowth_iff` gives the two stress inequalities.
- `FluidDynamics.Compression.window` gives the sharp interval for the final density.

## iii. Table of contents

- A. Testing all wave angles
- B. Transverse deformation

## iv. References

* P. Hunana et al., An introductory guide to fluid models with anisotropic temperatures,
  Part 1, Section 3. [ref: hunana_cgl_2019]
-/

@[expose] public noncomputable section

namespace FluidDynamics.Compression

open AnisotropicWaves DoubleAdiabatic Set

/-!

## A. Testing all wave angles

-/

/-- No strictly growing shear or compressive mode at any nonzero parallel wavenumber.
The two branches use the signed wavenumber and its square respectively. -/
def NoGrowth (ρ M P Q : ℝ) : Prop :=
  (∀ k : ℝ, k ≠ 0 → ¬ ∃ γ : ℝ, 0 < γ ∧ ρ * γ ^ 2 = k ^ 2 * (Q - (M + P))) ∧
  ∀ X Z : ℝ, 0 ≤ X → 0 < Z → ¬ CompressiveGrowth ρ M P Q X Z

/-- Either negative tension or a violation of the mirror inequality yields an
actual growing mode, with finite wavenumbers. Both boundary cases are included. -/
lemma noGrowth_iff {ρ M P Q : ℝ} (hr : 0 < ρ) (hm : 0 ≤ M) (hp : 0 ≤ P) (hq : 0 < Q) :
    NoGrowth ρ M P Q ↔ Q ≤ M + P ∧ P ^ 2 ≤ 3 * Q * (M + 2 * P) := by
  constructor
  · rintro ⟨hs, hc⟩
    have ht : Q ≤ M + P := le_of_not_gt fun h =>
      hs 1 one_ne_zero ((firehose_iff hr one_ne_zero).mpr h)
    refine ⟨ht, le_of_not_gt fun h => ?_⟩
    obtain ⟨X, hx, hg⟩ := (mirror_iff hr hm hp hq zero_lt_one ht).mpr h
    exact hc X 1 hx.le zero_lt_one hg
  · rintro ⟨ht, hb⟩
    constructor
    · exact fun k hk h => ht.not_gt ((firehose_iff hr hk).mp h)
    intro X Z hx hz hg
    apply ((compressive_iff hr hm hp hq hx hz).mp hg).not_ge
    exact add_nonneg (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ht)) hz.le)
      (mul_nonneg (sub_nonneg.mpr hb) hx)

/-- The stress tests reduce to a closed interval in the density ratio. -/
lemma scaled_iff {M r : ℝ} (hm : 0 ≤ M) (hr : 0 < r) :
    NoGrowth r (M * r ^ 2) (r ^ 2) r ↔ 1 / (M + 1) ≤ r ∧ r ≤ 3 * (M + 2) := by
  rw [noGrowth_iff hr (by positivity) (sq_nonneg _) hr, div_le_iff₀ (by positivity : 0 < M + 1)]
  apply and_congr
  · rw [← mul_le_mul_iff_left₀ hr (b := (1 : ℝ))]
    ring_nf
  · rw [← mul_le_mul_iff_left₀ (show 0 < r ^ 3 by positivity) (b := r)]
    ring_nf

/-!

## B. Transverse deformation

-/

/-- The two pressure laws propagate initially isotropic data to the precise
interval of final densities with no growing mode. -/
lemma window {r p q : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b) (hm : 0 ≤ M)
    (d : ℝ → ℝ) (hr : ∀ t ∈ Icc a b, 0 < r t)
    (hi : r a = 1) (hp : p a = 1) (hq : q a = 1)
    (hd : ∀ t ∈ Icc a b, HasDerivAt r (-d t * r t) t)
    (hP : ∀ t ∈ Icc a b, HasDerivAt p (-(2 * d t) * p t) t)
    (hQ : ∀ t ∈ Icc a b, HasDerivAt q (-d t * q t) t) :
    NoGrowth (r b) (M * r b ^ 2) (p b) (q b) ↔
      1 / (M + 1) ≤ r b ∧ r b ≤ 3 * (M + 2) := by
  obtain ⟨h₁, h₂⟩ := invariants_eq (ρ := r) (B := r) (p := p) (q := q) hab d (fun _ => 0)
    hr hr hd (fun t ht => by simpa using hd t ht)
    (fun t ht => by simpa using hP t ht) (fun t ht => by simpa using hQ t ht)
  have hb := hr b (right_mem_Icc.mpr hab)
  simp [perpendicular, parallel, hi, hp, hq] at h₁ h₂
  have hp' : p b = r b ^ 2 := by
    field_simp at h₁
    nlinarith
  have hq' : q b = r b := by
    field_simp at h₂
    exact h₂
  rw [hp', hq', scaled_iff hm hb]

end FluidDynamics.Compression
