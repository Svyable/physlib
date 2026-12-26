/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Electromagnetism.BoxChargeConservation
public import PhyslibAlpha.Plasma.SimonBalance
import Mathlib.Tactic.Ring

/-!

# Plasma wall losses from Maxwell's equations

The six face currents of a box determine the difference between radial and axial losses.

## i. Overview

Take the third coordinate along the chamber axis. Group the first two pairs of faces
as the side wall and the last pair as the ends. Suppose each group's outward current
is the ion loss minus the electron loss multiplied by their common charge magnitude.
This is an assumption about which species carry the measured current.

The integral continuity equation gives the correction for accumulating charge. With
steady charge, global ambipolarity follows without assuming that either group of faces
has zero current. Adding the three response laws then gives the Simon balance.

## ii. Key results

- `WallLoss.current_eq_charge_rate` includes charge accumulation inside the box.
- `WallLoss.globallyAmbipolar_of_steady` gives global balance at steady charge.
- `WallLoss.simonBalance_of_steady` combines field conservation with the response laws.

## iii. Table of contents

- A. Grouping the face currents
- B. Charge accumulation and steady balance

## iv. References

* Y. Raitses, Magnetically-enhanced Plasma Sources for Materials Processing Applications,
  [slide 20](https://gss.pppl.gov/2025/Lecture_Raitses_FIN.pdf#page=20). [ref: raitses2025sources]
-/

@[expose] public section

open Space Time MeasureTheory Set Electromagnetism Electromagnetism.ThreeDimension
open Electromagnetism.ElectromagneticPotential ContDiff

namespace Plasma.WallLoss

/-!

## A. Grouping the face currents

-/

/-- The side and end losses account separately for the currents through their faces. -/
def MatchesBox (L : WallLoss) (q : ℝ) (c : SpeedOfLight) (J : LorentzCurrentDensity 3)
    (t : Time) (a b : Fin 3 → ℝ) : Prop :=
  let I := fun i => J.boxFaceCurrent c t a b i (b i) - J.boxFaceCurrent c t a b i (a i)
  I 0 + I 1 = q * (L.ionSide - L.electronSide) ∧ I 2 = q * (L.ionEnd - L.electronEnd)

variable {L : WallLoss} {q : ℝ} {J : LorentzCurrentDensity 3} {t : Time} {a b : Fin 3 → ℝ}

/-- Summing the grouped outward currents converts the particle imbalance to electric current. -/
lemma MatchesBox.outward {c : SpeedOfLight} (hm : L.MatchesBox q c J t a b) :
    J.boxOutwardCurrent c t a b =
      q * (L.ionSide - L.electronSide - (L.electronEnd - L.ionEnd)) := by
  rw [LorentzCurrentDensity.boxOutwardCurrent, Fin.sum_univ_three]
  refine (congrArg₂ (· + ·) hm.1 hm.2).trans ?_
  ring

/-!

## B. Charge accumulation and steady balance

-/

variable {𝓕 : FreeSpace} {A : ElectromagneticPotential 3}

/-- The difference of the two return rates accounts for the charge accumulating in the box. -/
lemma current_eq_charge_rate (hm : L.MatchesBox q 𝓕.c J t a b) (hle : a ≤ b)
    (h : IsExtrema 𝓕 A J) (hA : ContDiff ℝ ∞ A) (hJ : ContDiff ℝ ∞ J) :
    q * (L.ionSide - L.electronSide - (L.electronEnd - L.ionEnd)) =
      - ∫ x in Icc a b, ∂ₜ (fun s => J.chargeDensity 𝓕.c s ⟨x⟩) t := by
  rw [← hm.outward]
  exact boxOutwardCurrent_eq A J t a b hle h hA hJ

/-- With steady charge the ion and electron losses agree after summing over all faces. -/
lemma globallyAmbipolar_of_steady (hm : L.MatchesBox q 𝓕.c J t a b) (hq : q ≠ 0)
    (hle : a ≤ b) (h : IsExtrema 𝓕 A J) (hA : ContDiff ℝ ∞ A) (hJ : ContDiff ℝ ∞ J)
    (hs : ∀ x ∈ Icc a b, ∂ₜ (fun s => J.chargeDensity 𝓕.c s ⟨x⟩) t = 0) :
    L.GloballyAmbipolar := by
  have hz := boxOutwardCurrent_eq_zero_of_steady A J t a b hle h hA hJ hs
  rw [hm.outward] at hz
  exact L.globallyAmbipolar_iff.mpr (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hq))

/-- Maxwell's equations supply the global constraint needed by the three response laws. -/
lemma simonBalance_of_steady {i₀ e₀ α β κ V : ℝ} (hm : L.MatchesBox q 𝓕.c J t a b)
    (hq : q ≠ 0) (hle : a ≤ b) (h : IsExtrema 𝓕 A J) (hA : ContDiff ℝ ∞ A)
    (hJ : ContDiff ℝ ∞ J)
    (hs : ∀ x ∈ Icc a b, ∂ₜ (fun s => J.chargeDensity 𝓕.c s ⟨x⟩) t = 0)
    (hi : L.ionSide = i₀ - α * V) (he : L.electronSide = e₀ + β * V)
    (hk : L.electronEnd - L.ionEnd = κ * V) : SimonBalance i₀ e₀ α β κ V L :=
  ⟨globallyAmbipolar_of_steady hm hq hle h hA hJ hs, hi, he, hk⟩

end Plasma.WallLoss
