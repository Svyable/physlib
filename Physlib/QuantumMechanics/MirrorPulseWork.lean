/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.QuantumMechanics.MirrorPulse
public import Physlib.QuantumMechanics.MirrorStress

/-!
# Stress work during a mirror pulse

Use the advanced null coordinate as a parameter on each smooth segment of a wall trajectory.

## i. Overview

A velocity jump need not have a well-defined instantaneous pressure power. We integrate
the moving segment using its own smooth extension, including both one-sided endpoint rates.
At the joins only the energy must agree. This excludes a separate impulsive energy transfer.
The net stress transfer includes the boundary current. The application assumes identification
of the initial and final stress integrals with the corresponding finite mode energies.

## ii. Key results

- `segment` derives energy transfer on a smooth segment between two joins.
- `pulse_work` gives strictly positive limiting net transfer for the sinusoidal pulse.

## iii. Table of contents

- A. Energy along a segment
- B. The sinusoidal pulse

## iv. References

- None.
-/

@[expose] public section

namespace QuantumMechanics.DynamicalCasimir.MirrorPulseWork

open MirrorStress MirrorPulse Mirror VacuumMixing Real intervalIntegral
noncomputable section

/-!
## A. Energy along a segment
-/

/-- Null energy between the fixed mirror and the event with coordinates `(u,p u)`. -/
def stored (f : ℝ → ℝ) (p u : ℝ) := ∫ x in p..u, f x

/-- Net inward energy per unit advanced coordinate. The two weights are the rates
of change of length and time with respect to the advanced coordinate. -/
def transfer (f : ℝ → ℝ) (p q u : ℝ) :=
  (1 - q) / 2 * density f ((u + p) / 2) ((u - p) / 2) -
  (1 + q) / 2 * flux f ((u + p) / 2) ((u - p) / 2)

lemma transfer_eq (f : ℝ → ℝ) (p q u : ℝ) :
    transfer f p q u = f u - f p * q := by
  unfold transfer density flux
  rw [show (u + p) / 2 - (u - p) / 2 = p by ring,
    show (u + p) / 2 + (u - p) / 2 = u by ring]
  ring

/-- A smooth extension of the retarded coordinate is needed only on this segment. -/
lemma segment {f p q : ℝ → ℝ} (hf : Continuous f) (hp : ∀ u, HasDerivAt p (q u) u)
    (hq : Continuous q) (a b : ℝ) :
    (∫ u in a..b, transfer f (p u) (q u) u) = stored f (p b) b - stored f (p a) a := by
  have hc : Continuous p := continuous_iff_continuousAt.mpr fun u ↦ (hp u).continuousAt
  have h (u : ℝ) := integral_hasDerivAt_right (hf.intervalIntegrable 0 u)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  simp only [transfer_eq]
  refine integral_eq_sub_of_hasDerivAt (f := fun u => stored f (p u) u) ?_
    ((hf.sub ((hf.comp hc).mul hq)).intervalIntegrable a b)
  intro u _
  convert (h u).sub ((h (p u)).comp u (hp u)) using 1
  funext x
  exact (integral_interval_sub_left (hf.intervalIntegrable 0 x)
    (hf.intervalIntegrable 0 (p x))).symm

/-!
## B. The sinusoidal pulse
-/

/-- Retarded coordinate extended from the moving segment alone. -/
def path (u : ℝ) := u - 2 + sin (2 * π * (u - 1)) / (64 * π)

/-- Slope on the moving segment. -/
def slope (u : ℝ) := 1 + cos (2 * π * (u - 1)) / 32

lemma path_eq (u : ℝ) (hu : u ∈ Set.uIcc (1 : ℝ) 3) : path u = ray u := by
  rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3)] at hu
  unfold path ray clip
  rw [max_eq_left (by linarith [hu.1]), min_eq_left (by linarith [hu.2])]

lemma path_deriv (u : ℝ) : HasDerivAt path (slope u) u := by
  have h := hasDerivAt_id' u
  have hd := (h.sub_const 2).add ((((h.sub_const 1).const_mul (2 * π)).sin).div_const (64 * π))
  convert hd using 1
  · rfl
  · unfold slope
    field_simp
    ring

/-- Stress transfer on the actual moving part of the pulse. -/
def work (f : ℝ → ℝ) := ∫ u in (1 : ℝ)..3, transfer f (ray u) (slope u) u

lemma work_eq {f : ℝ → ℝ} (hf : Continuous f) :
    work f = stored f 1 3 - stored f (-1) 1 := by
  have h := segment hf path_deriv (by unfold slope; fun_prop) 1 3
  rw [path_eq 3 (by simp), rest 3 le_rfl,
    show path 1 = -1 by norm_num [path], show (3 : ℝ) - 2 = 1 by norm_num] at h
  refine Eq.trans (integral_congr ?_) h
  intro u hu
  dsimp only
  rw [path_eq u hu]

/-- The endpoint identifications suffice. No work balance or summability is presumed. -/
lemma pulse_work {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {w : (n : ℕ) → Fin n → H} (hw : ∀ n, Orthonormal ℂ (w n))
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, Continuous (f n))
    (hi : ∀ n, stored (f n) (-1) 1 = vacuumEnergy (fun i : Fin n => frequency 1 i))
    (ho : ∀ n, stored (f n) 1 3 = (mixing out (hw n)).fieldEnergy (fun i => frequency 1 i)) :
    ∃ E : ℝ, 0 < E ∧ Filter.Tendsto (fun n => work (f n)) Filter.atTop (nhds E) := by
  have h (n : ℕ) : work (f n) = ∑ k ∈ window n, channel out k := by
    rw [work_eq (hf n), hi, ho, fieldEnergy_eq, add_sub_cancel_right]
    exact radiation_eq out (hw n)
  simp only [h]
  exact production

end
end QuantumMechanics.DynamicalCasimir.MirrorPulseWork
