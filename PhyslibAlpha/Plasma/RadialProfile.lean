/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.ConfinementLifetime
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-!

# Helical confinement with a radial profile

## i. Overview

Allow the radial drift amplitude to vary with the current flux label. For any
continuous positive profile bounded above on the real line, integrating its
reciprocal gives a global coordinate that straightens the radial equation.
This works without a Lipschitz assumption on the profile. The inverse coordinate
lifts exact extremizers back to physical trajectories.

## ii. Key results

- `exists_profile_chart` constructs the global coordinate.
- `profile_iff` transfers the full all-phase criterion in both directions.
- `profile_resonance` and `profile_detuned` give sharp times in terms of an integral.

## iii. Table of contents

- A. The reciprocal-profile coordinate
- B. Sharp confinement

## iv. References

* L. Spitzer, The Stellarator Concept. [ref: spitzer1958stellarator]
-/

@[expose] public noncomputable section

namespace Plasma.Stellarator

open Cyclotron Set

/-!

## A. The reciprocal-profile coordinate

-/

/-- Effective clearance for a radial speed multiplier `a`, starting at label `r₀`. -/
def clearance (a : ℝ → ℝ) (r₀ R : ℝ) : ℝ := ∫ u in r₀..R, (a u)⁻¹

variable {a : ℝ → ℝ} {M : ℝ} (hc : Continuous a) (hp : ∀ u, 0 < a u)
    (hm : ∀ u, a u ≤ M)

include hc hp hm in
/-- The speed cap forces the reciprocal integral to cover the whole real line. -/
lemma exists_profile_chart (r₀ : ℝ) :
    ∃ F : ℝ ≃o ℝ, (∀ r, F r = clearance a r₀ r) ∧
      ∀ r, HasDerivAt F (a r)⁻¹ r := by
  have hd (r : ℝ) : HasDerivAt (clearance a r₀) (a r)⁻¹ r :=
    ((hc.inv₀ (fun u => (hp u).ne')).integral_hasStrictDerivAt r₀ r).hasDerivAt
  have hs := strictMono_of_hasDerivAt_pos hd (fun r => inv_pos.mpr (hp r))
  have df : Differentiable ℝ (clearance a r₀) := fun r => (hd r).differentiableAt
  have hl (u : ℝ) : M⁻¹ ≤ deriv (clearance a r₀) u := by
    rw [(hd u).deriv]
    simpa only [one_div] using one_div_le_one_div_of_le (hp u) (hm u)
  have hM := (hp r₀).trans_le (hm r₀)
  have h0 : clearance a r₀ r₀ = 0 := by simp [clearance]
  have surj : Function.Surjective (clearance a r₀) := by
    intro z
    have hn := mul_nonneg hM.le (abs_nonneg z)
    have h₁ : r₀ - M * |z| ≤ r₀ := sub_le_self _ hn
    have h₂ : r₀ ≤ r₀ + M * |z| := le_add_of_nonneg_right hn
    have hl₁ := mul_sub_le_image_sub_of_le_deriv df hl h₁
    have hl₂ := mul_sub_le_image_sub_of_le_deriv df hl h₂
    rw [sub_sub_cancel, inv_mul_cancel_left₀ hM.ne', h0] at hl₁
    rw [add_sub_cancel_left, inv_mul_cancel_left₀ hM.ne', h0] at hl₂
    have hz : z ∈ Icc (clearance a r₀ (r₀ - M * |z|)) (clearance a r₀ (r₀ + M * |z|)) := by
      constructor <;> linarith [le_abs_self z, neg_le_abs z]
    obtain ⟨r, _, hr⟩ := intermediate_value_Icc (h₁.trans h₂) df.continuous.continuousOn hz
    exact ⟨r, hr⟩
  exact ⟨OrderIso.ofSurjective (OrderEmbedding.ofStrictMono _ hs) surj, fun _ => rfl, hd⟩

/-!

## B. Sharp confinement

-/

/-- The radial rate is the product of the local profile and the helical mode. -/
def ProfileSafe (a : ℝ → ℝ) (r₀ R ω D T : ℝ) : Prop :=
  ∀ v : ℂ, ‖v‖ = D → ∀ r : ℝ → ℝ, r 0 = r₀ →
    (∀ s, HasDerivAt r (a (r s) * (spin ω s * v).re) s) → ∀ t ∈ Icc 0 T, r t < R

include hc hp hm

/-- The inverse chart supplies trajectories for every entry phase, so the
transformed clearance is necessary as well as sufficient. -/
lemma profile_iff (r₀ R ω D T : ℝ) :
    ProfileSafe a r₀ R ω D T ↔ Confined ω D (clearance a r₀ R) T := by
  obtain ⟨F, hf, hd⟩ := exists_profile_chart hc hp hm r₀
  have hz : F r₀ = 0 := by simp [hf, clearance]
  have hi (z : ℝ) : HasDerivAt F.symm (a (F.symm z)) z := by
    have he := HasDerivAt.of_local_left_inverse (g := F.symm) (a := z)
      F.symm.continuous.continuousAt (hd (F.symm z))
      (inv_ne_zero (hp _).ne') (Filter.Eventually.of_forall F.apply_symm_apply)
    rwa [inv_inv] at he
  constructor
  · intro h v hv y hy t ht
    let r (s : ℝ) := F.symm (y s - y 0)
    have hr : r 0 = r₀ := by
      apply F.injective
      rw [hz]
      simp [r]
    have he (s : ℝ) : HasDerivAt r (a (r s) * (spin ω s * v).re) s :=
      (hi (y s - y 0)).comp s ((hy s).sub_const (y 0))
    have hlt := F.strictMono (h v hv r hr he t ht)
    rwa [show r t = F.symm (y t - y 0) from rfl, F.apply_symm_apply, hf] at hlt
  · intro h v hv r hr he t ht
    have hy (s : ℝ) : HasDerivAt (F ∘ r) (spin ω s * v).re s := by
      refine ((hd (r s)).comp s (he s)).congr_deriv ?_
      rw [inv_mul_cancel_left₀ (hp _).ne']
    have hlt := h v hv (F ∘ r) hy t ht
    rw [Function.comp_apply, Function.comp_apply, hr, hz, sub_zero, ← hf] at hlt
    exact F.strictMono.lt_iff_lt.mp hlt

/-- Resonant contact time for a radially varying amplitude. -/
lemma profile_resonance (r₀ R : ℝ) {D T : ℝ} (hD : 0 < D) (hT : 0 ≤ T) :
    ProfileSafe a r₀ R 0 D T ↔ T < clearance a r₀ R / D := by
  rw [profile_iff hc hp hm, resonant_lifetime hD hT]

/-- The reachable detuned threshold includes tangency in the physical coordinate. -/
lemma profile_detuned {r₀ R ω D T : ℝ} (hR : r₀ < R) (hω : ω ≠ 0) (hD : 0 < D)
    (hT : 0 ≤ T) (hr : clearance a r₀ R * |ω| ≤ 2 * D) :
    ProfileSafe a r₀ R ω D T ↔ T < contactTime ω D (clearance a r₀ R) := by
  obtain ⟨F, hf, _⟩ := exists_profile_chart hc hp hm r₀
  have hL : 0 < clearance a r₀ R := by
    have he := F.strictMono hR
    rw [hf, hf, show clearance a r₀ r₀ = 0 by simp [clearance]] at he
    exact he
  rw [profile_iff hc hp hm, detuned_lifetime hω hD hL hT hr]

end Plasma.Stellarator
