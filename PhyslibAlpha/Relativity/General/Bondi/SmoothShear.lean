/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Bondi.SmoothRotations
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Spin-two angular identities for smooth potentials

Compute both double divergences using real great-circle derivatives.

## i. Overview

The potential may be any smooth function of the radial vector, represented
by a smooth ambient extension to frame entries. The vertical rotation
therefore kills it. Commuting the two remaining derivatives produces the
curvature shift of two. As in `SkyGeodesic`, the shear components are
doubled. Only the positions of the frame vectors enter the calculation.

## ii. Key results

- `scalar_spin` derives invariance from radial dependence.
- `smooth_spin_law` gives the rotation of the two components.
- `smooth_electric` gives the shifted bi-Laplacian.
- `smooth_magnetic` gives the magnetic kernel.

## iii. Table of contents

- A. Scalar invariance
- B. Identification with great-circle derivatives
- C. Electric and magnetic potentials

## iv. References

* Flanagan and Nichols, arXiv:1510.03386, equations (2.24) and (4.3).
-/

@[expose] public section

namespace GeneralRelativity.Bondi.Sky

open Leg
open scoped ContDiff

/-!
## A. Scalar invariance
-/

/-- The potential depends only on the radial vector, with no azimuthal restriction. -/
def RadialScalar (f : Entries → ℝ) : Prop :=
  ∀ v w : Entries, (∀ i, v (radial, i) = w (radial, i)) → f v = f w

private lemma along_curve (f : SmoothField) (A : Entries →L[ℝ] Entries) (v : Entries)
    (γ : ℝ → Entries) (h₀ : γ 0 = v) (h : HasDerivAt γ (A v) 0) :
    deriv (fun s => f.val (γ s)) 0 = (drive A f).val v := by
  have hf := (contDiff_infty_iff_fderiv.mp (regular f)).1 v
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 h h₀.symm).deriv

/-- The vertical generator annihilates a scalar, by differentiation along the
line through a frame with its radial vector held fixed. -/
lemma scalar_spin {f : SmoothField} (h : RadialScalar f.val) : drive spinVelocity f = 0 := by
  apply Subtype.ext
  funext v
  let γ := fun t : ℝ => v + t • spinVelocity v
  have hd : HasDerivAt γ (spinVelocity v) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const
      (spinVelocity v)).const_add v)
  have he : (fun s => f.val (γ s)) = fun _ => f.val v := by
    funext s
    exact h _ _ fun i => by simp [γ, spinVelocity]
  change (drive spinVelocity f).val v = 0
  rw [← along_curve f spinVelocity v γ (by simp [γ]) hd, he]
  simp

/-!
## B. Identification with great-circle derivatives
-/

private lemma east_tangent (v : Entries) :
    HasDerivAt (alongEast v) (eastVelocity v) 0 := by
  apply hasDerivAt_pi.mpr
  rintro ⟨a, i⟩
  have h := alongEast_derivative v 0 (MvPolynomial.X (a, i))
  cases a <;> simpa [east, MvPolynomial.mkDerivation_X, alongEast, eastVelocity] using h

private lemma north_tangent (v : Entries) :
    HasDerivAt (alongNorth v) (northVelocity v) 0 := by
  apply hasDerivAt_pi.mpr
  rintro ⟨a, i⟩
  have h := alongNorth_derivative v 0 (MvPolynomial.X (a, i))
  cases a <;> simpa [north, MvPolynomial.mkDerivation_X, alongNorth, northVelocity] using h

/-- The first generator agrees with the great-circle derivative. -/
lemma east_flow (f : SmoothField) : dx f.val = (drive eastVelocity f).val := by
  funext v
  apply along_curve f eastVelocity v (alongEast v) _ (east_tangent v)
  funext ⟨a, i⟩
  cases a <;> simp [alongEast]

/-- The second generator agrees with the perpendicular great-circle derivative. -/
lemma north_flow (f : SmoothField) : dy f.val = (drive northVelocity f).val := by
  funext v
  apply along_curve f northVelocity v (alongNorth v) _ (north_tangent v)
  funext ⟨a, i⟩
  cases a <;> simp [alongNorth]

/-!
## C. Electric and magnetic potentials
-/

local notation "H" => drive eastVelocity
local notation "K" => drive northVelocity
local notation "R" => drive spinVelocity

/-- Trace of the two great-circle second derivatives. -/
noncomputable def lapFn (f : Entries → ℝ) := dx (dx f) + dy (dy f)

private lemma spin_plus {f : SmoothField} (h : R f = 0) :
    R (H f) = K f ∧ R (K f) = -(H f) := by
  have he := smooth_rotate_east f
  have hn := smooth_rotate_north f
  rw [h, map_zero, sub_zero] at he
  rw [h, map_zero, zero_sub] at hn
  exact ⟨he, by rw [← hn, neg_neg]⟩

private lemma gradient_shift {f : SmoothField} (h : R f = 0) :
    H (H (H f) - K (K f)) + K (H (K f) + K (H f)) = H (H (H f) + K (K f) + f + f) ∧
    H (H (K f) + K (H f)) - K (H (H f) - K (K f)) = K (H (H f) + K (K f) + f + f) := by
  have he := smooth_horizontal (H f)
  have hn := smooth_horizontal (K f)
  rw [(spin_plus h).1] at he
  rw [(spin_plus h).2] at hn
  have hh := sub_eq_zero.mp ((smooth_horizontal f).trans h)
  simp only [map_add, map_sub]
  constructor
  · rw [sub_eq_iff_eq_add.mp hn, hh]
    abel
  · rw [hh, sub_eq_iff_eq_add.mp he]
    abel

private lemma lift_add (f g : SmoothField) : f.val + g.val = (f + g : SmoothField).val := rfl

private lemma lift_sub (f g : SmoothField) : f.val - g.val = (f - g : SmoothField).val := rfl

private lemma lift_neg (f : SmoothField) : -f.val = (-f : SmoothField).val := rfl

/-- Infinitesimal change under a rotation of the tangent basis at fixed sky position. -/
noncomputable def vertical (f : Entries → ℝ) (v : Entries) : ℝ :=
  fderiv ℝ f v (spinVelocity v)

private lemma vertical_drive (f : SmoothField) : vertical f.val = (R f).val := rfl

/-- The two shear components transform with spin two under tangent rotations. -/
lemma smooth_spin_law {f : Entries → ℝ} (hf : ContDiff ℝ ∞ f) (hs : RadialScalar f) :
    vertical (plusFn f) = crossFn f + crossFn f ∧
    vertical (crossFn f) = -(plusFn f + plusFn f) := by
  let g : SmoothField := ⟨f, hf⟩
  have hg := scalar_spin (f := g) hs
  have he (p : SmoothField) : R (H p) = K p + H (R p) :=
    sub_eq_iff_eq_add.mp (smooth_rotate_east p)
  have hn (p : SmoothField) : R (K p) = -(H p) + K (R p) := by
    rw [← smooth_rotate_north p]
    abel
  change vertical (plusFn g.val) = crossFn g.val + crossFn g.val ∧
    vertical (crossFn g.val) = -(plusFn g.val + plusFn g.val)
  simp only [plusFn, crossFn, east_flow, north_flow, lift_add, lift_sub, lift_neg, vertical_drive]
  constructor
  · apply congrArg (fun z : SmoothField => z.val)
    simp only [map_sub, map_add, he, hn, hg, map_zero, map_neg]
    abel
  · apply congrArg (fun z : SmoothField => z.val)
    simp only [map_add, he, hn, hg, map_zero, map_neg]
    abel

/-- Double divergence of the doubled electric shear, without a polynomial hypothesis. -/
lemma smooth_electric {f : Entries → ℝ} (hf : ContDiff ℝ ∞ f) (hs : RadialScalar f) :
    divFn (plusFn f) (crossFn f) = lapFn (lapFn f) + lapFn f + lapFn f := by
  let g : SmoothField := ⟨f, hf⟩
  have h := gradient_shift (scalar_spin (f := g) hs)
  change divFn (plusFn g.val) (crossFn g.val) =
    lapFn (lapFn g.val) + lapFn g.val + lapFn g.val
  simp only [divFn, plusFn, crossFn, lapFn, east_flow, north_flow, lift_add, lift_sub]
  rw [h.1, h.2]
  apply congrArg (fun z : SmoothField => z.val)
  simp only [map_add]
  abel

/-- A magnetic shear has vanishing double divergence for every smooth scalar potential. -/
lemma smooth_magnetic {f : Entries → ℝ} (hf : ContDiff ℝ ∞ f) (hs : RadialScalar f) :
    divFn (-(crossFn f)) (plusFn f) = 0 := by
  let g : SmoothField := ⟨f, hf⟩
  have hg := scalar_spin (f := g) hs
  have h := gradient_shift hg
  have hr : R (H (H g) + K (K g) + g + g) = 0 := by
    have ha := sub_eq_iff_eq_add.mp (smooth_rotate_east (H g))
    have hb := smooth_rotate_north (K g)
    have hn : R (K (K g)) = K (R (K g)) - H (K g) := by
      rw [← hb]
      abel
    rw [map_add, map_add, map_add, ha, hn, (spin_plus hg).1, (spin_plus hg).2, map_neg, hg]
    abel
  change divFn (-(crossFn g.val)) (plusFn g.val) = (0 : SmoothField).val
  simp only [divFn, plusFn, crossFn, east_flow, north_flow, lift_add, lift_sub, lift_neg]
  apply congrArg (fun z : SmoothField => z.val)
  rw [map_neg, map_neg, sub_neg_eq_add,
    show -H (H (K g) + K (H g)) + K (H (H g) - K (K g)) =
      -(H (H (K g) + K (H g)) - K (H (H g) - K (K g))) by abel,
    h.1, h.2, map_neg, sub_eq_zero.mp ((smooth_horizontal _).trans hr)]
  abel

end GeneralRelativity.Bondi.Sky
