/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!

# Anisotropic plasma waves

Shear dispersion and the angular instability boundary in the double adiabatic fluid model.

## i. Overview

Let `M` be twice the magnetic pressure and let `P` and `Q` be perpendicular and
parallel pressures. The shear polarization feels the tension `M + P - Q`. The
compressive polarizations couple through the perpendicular pressure. We use
`X` and `Z` for the squares of the perpendicular and parallel wavenumbers.

We start with the linearized shear amplitude equations and the compressive
dispersion determinant. Growth means that a squared frequency is strictly negative.
The highly oblique threshold here is specific to the double adiabatic closure.
The kinetic mirror threshold differs from it.

## ii. Key results

- `FluidDynamics.AnisotropicWaves.shear_iff` derives the shear dispersion law.
- `FluidDynamics.AnisotropicWaves.firehose_iff` characterizes growing shear modes.
- `FluidDynamics.AnisotropicWaves.compressive_iff` gives the exact angular boundary.
- `FluidDynamics.AnisotropicWaves.mirror_iff` decides existence of an unstable angle.

## iii. Table of contents

- A. Shear modes
- B. Compressive modes
- C. The mirror threshold

## iv. References

* P. Hunana et al., An introductory guide to fluid models with anisotropic temperatures,
  Part 1, Section 3, equations (3.90) to (3.93). [ref: hunana_cgl_2019]
-/

@[expose] public noncomputable section

namespace FluidDynamics.AnisotropicWaves

open Set

/-!

## A. Shear modes

-/

/-- A nonzero velocity and relative field amplitude pair satisfying the linearized
transverse momentum and induction equations. -/
def ShearMode (ρ M P Q k ω : ℝ) : Prop :=
  ∃ u b : ℝ, (u ≠ 0 ∨ b ≠ 0) ∧ ρ * ω * u = -k * (M + P - Q) * b ∧ ω * b = -k * u

/-- The dispersion law is also sufficient, including zero frequency at marginal tension. -/
lemma shear_iff {ρ M P Q k ω : ℝ} (hk : k ≠ 0) :
    ShearMode ρ M P Q k ω ↔ ρ * ω ^ 2 = k ^ 2 * (M + P - Q) := by
  constructor
  · rintro ⟨u, b, hn, hm, hi⟩
    have hb : b ≠ 0 := by
      intro h
      rw [h, mul_zero] at hi
      exact hn.elim (fun hu => (mul_ne_zero (neg_ne_zero.mpr hk) hu) hi.symm) (fun h' => h' h)
    apply mul_right_cancel₀ hb
    linear_combination ρ * ω * hi - k * hm
  · intro h
    refine ⟨-ω, k, Or.inr hk, ?_, by ring⟩
    linear_combination -h

/-- A positive shear growth rate exists exactly when parallel pressure overcomes
the combined magnetic and perpendicular restoring stress. -/
lemma firehose_iff {ρ M P Q k : ℝ} (hr : 0 < ρ) (hk : k ≠ 0) :
    (∃ γ : ℝ, 0 < γ ∧ ρ * γ ^ 2 = k ^ 2 * (Q - (M + P))) ↔ M + P < Q := by
  constructor
  · rintro ⟨γ, hg, he⟩
    have h := mul_pos hr (sq_pos_of_pos hg)
    rw [he] at h
    exact sub_pos.mp (pos_of_mul_pos_right h (sq_nonneg k))
  · intro h
    have hp := div_pos (mul_pos (sq_pos_of_ne_zero hk) (sub_pos.mpr h)) hr
    exact ⟨_, Real.sqrt_pos.2 hp, by rw [Real.sq_sqrt hp.le, mul_div_cancel₀ _ hr.ne']⟩

/-!

## B. Compressive modes

-/

/-- The two by two compressive stiffness determinant shifted by `s` on the diagonal.
For growth rate `γ` the shift is `ρ γ²`. -/
def determinant (M P Q X Z s : ℝ) : ℝ :=
  ((M + 2 * P) * X + (M + P - Q) * Z + s) * (3 * Q * Z + s) - P ^ 2 * X * Z

/-- A growing compressive mode of the double adiabatic fluid dispersion equation. -/
def CompressiveGrowth (ρ M P Q X Z : ℝ) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ determinant M P Q X Z (ρ * γ ^ 2) = 0

private lemma positive_root_iff {T D : ℝ} (ht : 0 ≤ T) :
    (∃ s : ℝ, 0 < s ∧ s ^ 2 + T * s + D = 0) ↔ D < 0 := by
  constructor
  · rintro ⟨s, hs, he⟩
    linarith [sq_pos_of_pos hs, mul_nonneg ht hs.le]
  · intro hd
    let g (s : ℝ) := s ^ 2 + T * s + D
    have hc : ContinuousOn g (Icc 0 (1 - D)) :=
      (continuousOn_id.pow 2 |>.add (continuousOn_const.mul continuousOn_id)).add
        continuousOn_const
    have hl : g 0 < 0 := by simpa [g] using hd
    have hu : 0 ≤ g (1 - D) := by
      unfold g
      nlinarith [mul_nonneg ht (show 0 ≤ 1 - D by linarith)]
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc (by linarith : 0 ≤ 1 - D) hc ⟨hl.le, hu⟩
    exact ⟨s, hs.1.lt_of_ne (fun e => hl.ne (e.symm ▸ he)), he⟩

/-- The sign test at a fixed angle includes the parallel firehose contribution
and the competing oblique pressure contribution. -/
lemma compressive_iff {ρ M P Q X Z : ℝ} (hr : 0 < ρ) (hm : 0 ≤ M) (hp : 0 ≤ P)
    (hq : 0 < Q) (hx : 0 ≤ X) (hz : 0 < Z) :
    CompressiveGrowth ρ M P Q X Z ↔
      3 * Q * (M + P - Q) * Z + (3 * Q * (M + 2 * P) - P ^ 2) * X < 0 := by
  let T := (M + 2 * P) * X + (M + P + 2 * Q) * Z
  let D := Z * (3 * Q * (M + P - Q) * Z + (3 * Q * (M + 2 * P) - P ^ 2) * X)
  have ht : 0 ≤ T := by unfold T; positivity
  have he (s : ℝ) : determinant M P Q X Z s = s ^ 2 + T * s + D := by
    unfold determinant T D
    ring
  rw [← mul_lt_mul_iff_right₀ hz, mul_zero, ← positive_root_iff ht]
  constructor
  · rintro ⟨γ, hg, h⟩
    exact ⟨_, mul_pos hr (sq_pos_of_pos hg), (he _).symm.trans h⟩
  · rintro ⟨s, hs, h⟩
    have hv := div_pos hs hr
    refine ⟨_, Real.sqrt_pos.2 hv, ?_⟩
    rw [Real.sq_sqrt hv.le, mul_div_cancel₀ _ hr.ne', he]
    exact h

/-!

## C. The mirror threshold

-/

/-- With nonnegative tension and fixed positive parallel wavenumber squared, some
finite obliquity is unstable exactly above the fluid mirror threshold. -/
lemma mirror_iff {ρ M P Q Z : ℝ} (hr : 0 < ρ) (hm : 0 ≤ M) (hp : 0 ≤ P)
    (hq : 0 < Q) (hz : 0 < Z) (ht : Q ≤ M + P) :
    (∃ X : ℝ, 0 < X ∧ CompressiveGrowth ρ M P Q X Z) ↔ 3 * Q * (M + 2 * P) < P ^ 2 := by
  let A := 3 * Q * (M + P - Q) * Z
  let D := P ^ 2 - 3 * Q * (M + 2 * P)
  have ha : 0 ≤ A := mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ht)) hz.le
  constructor
  · rintro ⟨X, hx, hg⟩
    have h := (compressive_iff hr hm hp hq hx.le hz).mp hg
    by_contra! hn
    exact h.not_ge (add_nonneg ha (mul_nonneg (sub_nonneg.mpr hn) hx.le))
  · intro h
    have hd : 0 < D := sub_pos.mpr h
    have hx := div_pos (show 0 < A + 1 by linarith) hd
    refine ⟨_, hx, (compressive_iff hr hm hp hq hx.le hz).mpr ?_⟩
    rw [show 3 * Q * (M + 2 * P) - P ^ 2 = -D by unfold D; ring, neg_mul,
      mul_div_cancel₀ _ hd.ne']
    unfold A
    linarith

end FluidDynamics.AnisotropicWaves
