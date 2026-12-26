/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Linearized.GaugeInvariance
public import PhyslibAlpha.Relativity.General.Metrics.Linearized.VacuumFrame

/-!
# Gauge-invariant tidal detector response

A differential-arm gradiometer reads a contraction of the electric curvature.

## i. Overview

The response is the difference of two longitudinal relative accelerations per
unit separation, with geodesic deviation in the short-arm limit. A rotated pair
recovers the second polarization. The result also holds after arbitrary linear
postprocessing of a finite set of readings.

## ii. Key results

- `detector_gauge` proves pointwise invariance for a smooth displacement.
- `detector_filter_gauge` covers linear combinations at arbitrary events.
- `detector_polarizations` recovers both transverse tidal amplitudes.

## iii. Table of contents

- A. Differential arms
- B. Two orientations

## iv. References

* Direct derivation using the component conventions in the imported modules.
-/

@[expose] public section

namespace GeneralRelativity.Metrics.Linearized

open scoped SpaceTime

/-!
## A. Differential arms
-/

/-- Longitudinal tidal acceleration, with the minus sign from geodesic deviation. -/
noncomputable def armTide (E : SpatialBlock) (u : Fin 3 → ℝ) : ℝ :=
  -∑ i, ∑ j, u i * E i j * u j

/-- Differential response of two arms at one event. -/
noncomputable def detector (P : MetricPerturbation 3) (x : SpaceTime 3)
    (u v : Fin 3 → ℝ) : ℝ :=
  armTide (tidalBlock P x) u - armTide (tidalBlock P x) v

variable {P : MetricPerturbation 3} {ξ : SpaceTime 3 → SpaceTime 3}

/-- The response depends only on curvature, even for time-dependent gauge changes. -/
lemma detector_gauge {x : SpaceTime 3} (h : P.IsC2At x)
    (hg : ∀ i, ContDiff ℝ 3 (fun z => ξ z i)) (u v : Fin 3 → ℝ) :
    detector (P.gaugeTransform ξ) x u v = detector P x u v := by
  have he : tidalBlock (P.gaugeTransform ξ) x = tidalBlock P x := by
    funext i j
    exact linearizedRiemann_gaugeTransform h hg _ _ _ _
  unfold detector
  rw [he]

/-- Gauge invariance survives time delays, changing arm orientations and signed weights. -/
lemma detector_filter_gauge {n : ℕ} (x : Fin n → SpaceTime 3) (w : Fin n → ℝ)
    (u v : Fin n → Fin 3 → ℝ) (h : ∀ k, P.IsC2At (x k))
    (hg : ∀ i, ContDiff ℝ 3 (fun z => ξ z i)) :
    ∑ k, w k * detector (P.gaugeTransform ξ) (x k) (u k) (v k) =
      ∑ k, w k * detector P (x k) (u k) (v k) := by
  apply Finset.sum_congr rfl
  intro k _
  rw [detector_gauge (h k) hg]

/-!
## B. Two orientations
-/

/-- Orthogonal arms at zero and forty-five degrees isolate both tidal polarizations.
The rotated arms use a common normalization with twice its square equal to one. -/
lemma detector_polarizations {x : SpaceTime 3} {p q s : ℝ} (hn : 2 * s ^ 2 = 1)
    (ht : tidalBlock P x = ![![p, q, 0], ![q, -p, 0], ![0, 0, 0]]) :
    detector P x ![1, 0, 0] ![0, 1, 0] = -2 * p ∧
    detector P x ![s, s, 0] ![s, -s, 0] = -2 * q := by
  constructor
  · norm_num [detector, ht, armTide, Fin.sum_univ_three]
    ring
  · norm_num [detector, ht, armTide, Fin.sum_univ_three]
    linear_combination -2 * q * hn

/-- For an outgoing transverse wave the sum of the squared readings is the full
superenergy density in the normalization of the two polarizations. -/
lemma detector_power {x : SpaceTime 3} {p q s : ℝ} (hn : 2 * s ^ 2 = 1)
    (ht : tidalBlock P x = ![![p, q, 0], ![q, -p, 0], ![0, 0, 0]]) :
    detector P x ![1, 0, 0] ![0, 1, 0] ^ 2 +
      detector P x ![s, s, 0] ![s, -s, 0] ^ 2 = 4 * (p ^ 2 + q ^ 2) := by
  obtain ⟨hp, hq⟩ := detector_polarizations hn ht
  rw [hp, hq]
  ring

end GeneralRelativity.Metrics.Linearized
