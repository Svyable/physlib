/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Bondi.SmoothShear
public import Mathlib.Analysis.Real.Sqrt

/-!
# Full-sphere polarization estimates

Separate the electric lower bound from the magnetic obstruction.

## i. Overview

Both polarizations are retained in the Euclidean amplitude. In the electric
sector an explicit smooth scalar potential forces the constant in any
uniform estimate to be at least 38/143. In the magnetic sector no bound
from the scalar double divergence alone is possible. These are angular
statements, with no assumption of a spacetime realization.

## ii. Key results

- `smooth_witness` proves the source norm and amplitude bounds together.
- `estimate_floor` gives a necessary condition on any candidate constant.
- `unbounded_magnetic` shows the information lost by the scalar projection.

## iii. Table of contents

- A. Polarization and scalar source
- B. Electric lower bound
- C. Magnetic obstruction

## iv. References

* Direct consequences of `SkyCounterexample` and `SmoothShear`.
-/

@[expose] public section

namespace GeneralRelativity.Bondi.Sky

open Leg
open scoped ContDiff

/-!
## A. Polarization and scalar source
-/

/-- Euclidean polarization amplitude, undoing the factor two in the Hessians. -/
noncomputable def amplitude (p q : Entries → ℝ) (v : Entries) : ℝ :=
  Real.sqrt ((p v / 2) ^ 2 + (q v / 2) ^ 2)

/-- A single component gives a lower bound in every tangent basis. -/
lemma component_le (p q : Entries → ℝ) (v : Entries) :
    |p v / 2| ≤ amplitude p q v := by
  unfold amplitude
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

/-- Exchanging polarizations with a sign change preserves the measured amplitude. -/
lemma amplitude_rotate (p q : Entries → ℝ) (v : Entries) :
    amplitude (-q) p v = amplitude p q v := by
  unfold amplitude
  rw [Pi.neg_apply, neg_div, neg_sq, add_comm]

/-- The scalar driving the electric reconstruction, in physical normalization. -/
noncomputable def electricSource (f : Entries → ℝ) (v : Entries) : ℝ :=
  (lapFn (lapFn f) v + lapFn f v + lapFn f v) / 2

/-- A candidate uniform estimate for smooth potentials on the whole sphere. -/
def ElectricEstimate (K : ℝ) : Prop :=
  ∀ f : Entries → ℝ, ContDiff ℝ ∞ f → RadialScalar f →
    (∀ v, IsFrame v → |electricSource f v| ≤ 1) →
    ∀ v, IsFrame v → amplitude (plusFn f) (crossFn f) v ≤ K

/-!
## B. Electric lower bound
-/

private lemma regular_polynomial (p : Field) : ContDiff ℝ ∞ (realize p) := by
  unfold realize
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact contDiff_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (ContinuousLinearMap.proj i : Entries →L[ℝ] ℝ).contDiff

private lemma witness_scalar : RadialScalar (realize skyPotential) := by
  intro v w h
  simp only [realize, skyPotential, map_add, map_sub, map_mul, MvPolynomial.eval_C, mono,
    coord, map_pow, MvPolynomial.eval_X, h]

private lemma plus_value (p : Field) (v : Entries) :
    plusFn (realize p) v = MvPolynomial.eval v (plus p) := by
  have he (q : Field) : dx (realize q) = realize (east q) := by
    funext w
    have hw : alongEast w 0 = w := by
      funext ⟨a, i⟩
      cases a <;> simp [alongEast]
    simpa only [hw] using! (alongEast_derivative w 0 q).deriv
  have hn (q : Field) : dy (realize q) = realize (north q) := by
    funext w
    have hw : alongNorth w 0 = w := by
      funext ⟨a, i⟩
      cases a <;> simp [alongNorth]
    simpa only [hw] using! (alongNorth_derivative w 0 q).deriv
  simp only [plusFn, he, hn, Pi.sub_apply]
  simp only [realize, plus, map_sub]

private lemma source_value (v : Entries) :
    electricSource (realize skyPotential) v =
      divFn (plusFn (realize skyPotential)) (crossFn (realize skyPotential)) v / 2 := by
  simp only [smooth_electric (regular_polynomial _) witness_scalar, electricSource, Pi.add_apply]

/-- The potential is smooth, its scalar source attains unit norm, and its
polarization amplitude at the north pole is at least 38/143. -/
lemma smooth_witness :
    ∃ f : Entries → ℝ, ContDiff ℝ ∞ f ∧ RadialScalar f ∧
      (∀ v, IsFrame v → |electricSource f v| ≤ 1) ∧
      (∃ v, IsFrame v ∧ electricSource f v = 1) ∧
      38 / 143 ≤ amplitude (plusFn f) (crossFn f) pole := by
  refine ⟨realize skyPotential, regular_polynomial _, witness_scalar, ?_, ?_, ?_⟩
  · intro v hv
    rw [source_value, div_realize, realize, source_equation hv]
    exact source_bound (disk hv)
  · obtain ⟨v, hv, he⟩ := source_attained
    exact ⟨v, hv, (source_value v).trans he⟩
  · apply le_trans _ (component_le _ _ _)
    rw [plus_value, pole_shear]
    norm_num

/-- Every valid displacement bound in the electric sector pays at least 38/143. -/
lemma estimate_floor {K : ℝ} (h : ElectricEstimate K) : 38 / 143 ≤ K := by
  obtain ⟨f, hf, hs, hb, _, hp⟩ := smooth_witness
  exact hp.trans (h f hf hs hb pole pole_frame)

/-- The sharp axisymmetric estimate fails for smooth full-sphere data. -/
lemma no_quarter_estimate : ¬ ElectricEstimate (1 / 4) := by
  intro h
  have := estimate_floor h
  norm_num at this

/-!
## C. Magnetic obstruction
-/

/-- The scalar source cannot control both parities. A magnetic potential can
produce arbitrarily large polarization amplitude with identically zero source. -/
lemma unbounded_magnetic (M : ℝ) :
    ∃ f : Entries → ℝ, ContDiff ℝ ∞ f ∧ RadialScalar f ∧
      divFn (-(crossFn f)) (plusFn f) = 0 ∧
      M < amplitude (-(crossFn f)) (plusFn f) pole := by
  let r := (M + 1) * 143 / 38
  let p : Field := MvPolynomial.C r * skyPotential
  have hs : RadialScalar (realize p) := by
    intro v w h
    change MvPolynomial.eval v (MvPolynomial.C r * skyPotential) =
      MvPolynomial.eval w (MvPolynomial.C r * skyPotential)
    rw [map_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_C]
    exact congrArg (r * ·) (witness_scalar v w h)
  have hp : plus p = MvPolynomial.C r * plus skyPotential := by
    simp only [p, plus, Derivation.leibniz, MvPolynomial.derivation_C, smul_eq_mul,
      mul_zero, add_zero]
    ring
  refine ⟨realize p, regular_polynomial _, hs, smooth_magnetic (regular_polynomial _) hs, ?_⟩
  rw [amplitude_rotate]
  apply lt_of_lt_of_le _ (component_le _ _ _)
  apply lt_of_lt_of_le _ (le_abs_self _)
  rw [plus_value, hp, map_mul, MvPolynomial.eval_C, mul_div_assoc, pole_shear]
  unfold r
  linarith

end GeneralRelativity.Bondi.Sky
