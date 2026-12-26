/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.SlabFlux
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Perturbation tolerance of a magnetic slab

The minimum frequency loss allowing first-pass contact is an explicit flux margin.

## i. Overview

Consider a normal launch from zero towards a positive wall R with transverse
speed V. Measure the axial field in signed frequency units, multiplying the
field by charge divided by mass. The nominal profile is b + 3 c X². A reduction
by at most δ includes errors depending on time and the other coordinates.

A loss below b + c R² − V / R rules out contact on the first outward leg.
For the static field reduced everywhere by δ, with δ below b, contact occurs
exactly at or above the threshold. This sharpness statement is conditional
on a solution of the weakest profile. It includes tangency at equality.
For that profile the same strict margin excludes both walls for all time.

## ii. Key results

- `TransverseMotion.first_pass_confined` allows a varying frequency error.
- `TransverseMotion.weakest_contact_iff` proves sharpness in the positive frequency regime.
- `TransverseMotion.slab_confined` excludes both walls for the static profile.
- `IsSolution.slab_first_pass` applies the comparison to the full Lorentz equations.

## iii. Table of contents

- A. Flux margin
- B. Perturbed and static fields

## iv. References

* The comparison uses the flux integral in `ChargedParticle.TransverseMotion`.
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.ChargedParticle

open Real Set

/-!

## A. Flux margin

-/

/-- Signed frequency loss at which the outward flux budget is exactly exhausted. -/
def slabTolerance (b c V R : ℝ) : ℝ := b + c * R ^ 2 - V / R

variable {b c V R δ : ℝ}

/-- Dividing the impulse margin by the wall distance converts it to a frequency. -/
lemma slabFlux_le_iff (hr : 0 < R) :
    slabFlux (b - δ) c R ≤ V ↔ slabTolerance b c V R ≤ δ := by
  rw [slabFlux, slabTolerance, sub_le_comm, le_div_iff₀ hr]
  constructor <;> intro h <;> linarith

/-!

## B. Perturbed and static fields

-/

namespace TransverseMotion

variable {Ω X U W : ℝ → ℝ} {T : ℝ}

/-- Every point through the first stop is strictly inside the wall for subcritical loss. -/
lemma first_pass_confined (h : TransverseMotion Ω X U W) (hx : X 0 = 0) (hw : W 0 = 0)
    (hu : 0 < U 0) (hb : δ < b) (hc : 0 ≤ c) (hr : 0 < R) (ht : FirstTurn U T)
    (ho : ∀ r ∈ Icc 0 T, b + 3 * c * X r ^ 2 - δ ≤ Ω r)
    (hd : δ < slabTolerance b c (U 0) R) :
    ∀ r ∈ Icc 0 T, X r < R := by
  have hv (r : ℝ) (hm : r ∈ Icc 0 T) : 0 ≤ U r := by
    rcases hm.2.eq_or_lt with e | e
    · rw [e, ht.2.1]
    · exact (ht.2.2 r ⟨hm.1, e⟩).le
  have he := h.slab_bound (b := b - δ) (c := c) hx hw hu.le ht.1.le hv
    (fun r hm => by linarith [ho r hm])
  have hf : U 0 < slabFlux (b - δ) c R :=
    lt_of_not_ge fun hle => hd.not_ge ((slabFlux_le_iff hr).mp hle)
  have hl := (slabFlux_strictMono (sub_pos.mpr hb) hc).lt_iff_lt.mp (he.trans_lt hf)
  intro r hm
  exact lt_of_le_of_lt ((h.strictMonoOn_firstTurn ht).monotoneOn hm
    (right_mem_Icc.mpr ht.1.le) hm.2) hl

/-- Under the field bound alone a first turn exists and the full first pass is safe.
The bound is needed only up to the predicted deadline. -/
lemma safe_first_turn (h : TransverseMotion Ω X U W) (hx : X 0 = 0) (hw : W 0 = 0)
    (hu : 0 < U 0) (hb : δ < b) (hc : 0 ≤ c) (hr : 0 < R)
    (ho : ∀ r ∈ Icc 0 (π / 2 / (b - δ)), b + 3 * c * X r ^ 2 - δ ≤ Ω r)
    (hd : δ < slabTolerance b c (U 0) R) :
    ∃ t ≤ π / 2 / (b - δ), FirstTurn U t ∧ ∀ r ∈ Icc 0 t, X r < R := by
  have hmin (r : ℝ) (hm : r ∈ Icc 0 (π / 2 / (b - δ))) : b - δ ≤ Ω r := by
    have hn : 0 ≤ 3 * c * X r ^ 2 := by positivity
    linarith [ho r hm]
  obtain ⟨t, he, ht⟩ := h.exists_firstTurn hu hw (sub_pos.mpr hb) hmin
  exact ⟨t, he, ht, h.first_pass_confined hx hw hu hb hc hr ht
    (fun r hm => ho r ⟨hm.1, hm.2.trans he⟩) hd⟩

/-- The weakest static profile reaches the wall on its first leg exactly at or above
the tolerance, with an explicit bound on the time of the stop. -/
lemma weakest_contact_iff (h : TransverseMotion Ω X U W) (hx : X 0 = 0) (hw : W 0 = 0)
    (hu : 0 < U 0) (hb : δ < b) (hc : 0 ≤ c) (hr : 0 < R)
    (ho : ∀ r, Ω r = b - δ + 3 * c * X r ^ 2) :
    ∃ t ≤ π / 2 / (b - δ), FirstTurn U t ∧
      ((∃ r ∈ Icc 0 t, X r = R) ↔ slabTolerance b c (U 0) R ≤ δ) := by
  have hmin (r : ℝ) : b - δ ≤ Ω r := by
    rw [ho]
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨t, he, ht⟩ := h.exists_firstTurn hu hw (sub_pos.mpr hb) (fun r _ => hmin r)
  exact ⟨t, he, ht, (h.slab_contact_iff hx hw hu (sub_pos.mpr hb) hc ho ht hr.le).trans
    (slabFlux_le_iff hr)⟩

/-- A static profile above the critical strength excludes both walls at every time. -/
lemma slab_confined (h : TransverseMotion Ω X U W) (hx : X 0 = 0) (hw : W 0 = 0)
    (hu : 0 < U 0) (hb : δ < b) (hc : 0 ≤ c) (hr : 0 < R)
    (ho : ∀ r, Ω r = b - δ + 3 * c * X r ^ 2)
    (hd : δ < slabTolerance b c (U 0) R) (t : ℝ) : |X t| < R := by
  have he := h.flux_integral (F := slabFlux (b - δ) c)
    (fun r => by rw [ho]; exact slabFlux_deriv _ _ _) t 0
  have hz : slabFlux (b - δ) c (X 0) = 0 := by simp [hx, slabFlux]
  rw [hw, hz, add_zero] at he
  have hs := h.speed_sq t 0
  rw [hw] at hs
  have hv : |W t| ≤ U 0 := by
    rw [← sq_le_sq₀ (abs_nonneg _) hu.le, sq_abs]
    linarith [sq_nonneg (U t)]
  have hf : U 0 < slabFlux (b - δ) c R :=
    lt_of_not_ge fun hle => hd.not_ge ((slabFlux_le_iff hr).mp hle)
  have hn : slabFlux (b - δ) c (-R) = -slabFlux (b - δ) c R := by
    unfold slabFlux
    ring
  have hm := slabFlux_strictMono (sub_pos.mpr hb) hc
  rw [abs_le] at hv
  rw [abs_lt]
  constructor
  · apply hm.lt_iff_lt.mp
    linarith
  · apply hm.lt_iff_lt.mp
    linarith

end TransverseMotion

open Time Electromagnetism TransverseMotion

/-- A lower bound on the axial magnetic field in signed frequency units suffices for
first-pass confinement of the full particle even with nonzero axial velocity. -/
lemma IsSolution.slab_first_pass {S : ChargedParticle} {B : MagneticField} {x : Time → Space}
    (h : S.IsSolution 0 B x) (h₀ : ∀ t, B t (x t) 0 = 0) (h₁ : ∀ t, B t (x t) 1 = 0)
    (hx : x 0 0 = 0) (hw : ∂ₜᵥ x 0 1 = 0) (hu : 0 < ∂ₜᵥ x 0 0)
    (hb : δ < b) (hc : 0 ≤ c) (hr : 0 < R)
    (ho : ∀ t, toRealCLE t ∈ Icc 0 (π / 2 / (b - δ)) →
      b + 3 * c * (x t 0) ^ 2 - δ ≤ S.charge / S.mass * B t (x t) 2)
    (hd : δ < slabTolerance b c (∂ₜᵥ x 0 0) R) :
    ∃ t ≤ π / 2 / (b - δ), FirstTurn (fun r => ∂ₜᵥ x (toRealCLE.symm r) 0) t ∧
      ∀ r ∈ Icc 0 t, x (toRealCLE.symm r) 0 < R := by
  refine (h.transverseMotion h₀ h₁).safe_first_turn (by rwa [map_zero])
    (by rwa [map_zero]) (by rwa [map_zero]) hb hc hr ?_ (by rwa [map_zero])
  intro r hm
  exact ho (toRealCLE.symm r) (by rwa [ContinuousLinearEquiv.apply_symm_apply])

end ClassicalMechanics.ChargedParticle
