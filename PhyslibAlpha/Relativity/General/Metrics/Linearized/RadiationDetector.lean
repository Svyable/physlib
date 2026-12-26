/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Linearized.VacuumRadiation
public import PhyslibAlpha.Relativity.General.Metrics.Linearized.WaveDetector

/-!
# Flux and detector power in an outgoing wave

Two tidal readings measure the superenergy flux of a transverse outgoing mode.

## i. Overview

The axis-wise flux deficit is a nonnegative sum. It vanishes precisely when
the longitudinal components vanish and the transverse rows are related by a
quarter turn. In that case the vacuum symmetries leave just two polarizations.

## ii. Key results

- `bel_flux_le` bounds the outgoing flux by the density.
- `bel_flux_eq_iff` characterizes equality row by row.
- `radiation_detector` identifies the flux with the measured quadratic response.

## iii. Table of contents

- A. Flux bound
- B. A detector for a saturating field

## iv. References

* Direct derivation using the component conventions in the imported modules.
-/

@[expose] public section

namespace GeneralRelativity.Metrics.Linearized

open scoped SpaceTime

/-!
## A. Flux bound
-/

/-- The component of the flux along any chosen coordinate axis is at most the density. -/
lemma bel_flux_le (E B : SpatialBlock) (k : Fin 3) : belFlux E B k ≤ belDensity E B := by
  apply sub_nonneg.mp
  rw [bel_flux_gap]
  exact Finset.sum_nonneg fun _ _ => by positivity

/-- Equality selects the outgoing transverse mode, including the zero field. -/
lemma bel_flux_eq_iff (E B : SpatialBlock) (k : Fin 3) :
    belFlux E B k = belDensity E B ↔
      ∀ i, E i k = 0 ∧ B i k = 0 ∧ E i (k + 1) = B i (k + 2) ∧
        E i (k + 2) = -B i (k + 1) := by
  rw [eq_comm, ← sub_eq_zero, bel_flux_gap, Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => by positivity)]
  simp only [Finset.mem_univ, forall_const]
  apply forall_congr'
  intro i
  constructor
  · intro h
    have ha := sq_nonneg (E i k)
    have hb := sq_nonneg (B i k)
    have hc := sq_nonneg (E i (k + 1) - B i (k + 2))
    have hd := sq_nonneg (E i (k + 2) + B i (k + 1))
    refine ⟨?_, ?_, sub_eq_zero.mp ?_, eq_neg_of_add_eq_zero_left ?_⟩ <;>
      apply sq_eq_zero_iff.mp <;> linarith
  · rintro ⟨ha, hb, hc, hd⟩
    rw [ha, hb, hc, hd]
    ring

/-!
## B. A detector for a saturating field
-/

/-- No polarization ansatz is needed once the measured fields saturate the flux bound. -/
lemma radiation_detector {P : MetricPerturbation 3} {x : SpaceTime 3} {s : ℝ}
    (h : P.IsC2At x) (hv : linearizedEinsteinVacuum P) (hn : 2 * s ^ 2 = 1)
    (hf : belFlux (tidalBlock P x) (magneticBlock (loweredCurvature P x)) 2 =
      belDensity (tidalBlock P x) (magneticBlock (loweredCurvature P x))) :
    detector P x ![1, 0, 0] ![0, 1, 0] ^ 2 + detector P x ![s, s, 0] ![s, -s, 0] ^ 2 =
      belFlux (tidalBlock P x) (magneticBlock (loweredCurvature P x)) 2 := by
  let E := tidalBlock P x
  let B := magneticBlock (loweredCurvature P x)
  have he : ∀ i, E i 2 = 0 ∧ B i 2 = 0 ∧ E i 0 = B i 1 ∧ E i 1 = -B i 0 :=
    (bel_flux_eq_iff E B 2).mp hf
  have ht : E 0 0 + E 1 1 + E 2 2 = 0 := by
    simpa only [Fin.sum_univ_three] using hv.tidal_trace x
  have hs (i j : Fin 3) : E i j = E j i := tidalBlock_symm h i j
  have hu : E = ![![E 0 0, E 0 1, 0], ![E 0 1, -E 0 0, 0], ![0, 0, 0]] := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith [he 0, he 1, he 2, hs 1 0, hs 2 0, hs 2 1]
  have hw : B = ![![-E 0 1, E 0 0, 0], ![E 0 0, E 0 1, 0], ![0, 0, 0]] := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith [he 0, he 1, he 2, hs 1 0, hs 2 0, hs 2 1]
  rw [detector_power (P := P) (x := x) hn hu]
  change _ = belFlux E B 2
  conv_rhs => rw [hu, hw]
  exact ((bel_radiation (E 0 0) (E 0 1)).1.trans (bel_radiation (E 0 0) (E 0 1)).2).symm

end GeneralRelativity.Metrics.Linearized
