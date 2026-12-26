/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!

# Third order confinement for fast gyromotion

Three angular cancellations control excursions over times quadratic in frequency.

## i. Overview

In a fixed transverse plane let the sampled rotation frequency be α times Ω.
The perpendicular velocities obey pure rotation with no transverse electric force.
With K the reciprocal of Ω, define J by J Ω = K' and H by H Ω = J'.
Each step integrates the oscillating velocity once more. Bounds are conditional
on control of the sampled derivatives through third order. This model does not
account for drift from rotation of the plane itself.

## ii. Key results

- `FluidDynamics.GyroConfinement.third_order` identifies the residual exactly.
- `FluidDynamics.GyroConfinement.long_time` gives an inverse frequency enclosure.

## iii. Table of contents

- A. Angular corrections
- B. Long time estimate

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition,
  for fast gyromotion. [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public noncomputable section

namespace FluidDynamics.GyroConfinement

open Set

/-!

## A. Angular corrections

-/

variable {x u v K J H : ℝ → ℝ} {α t : ℝ}

/-- Endpoint correction at the scale of the third power of frequency. -/
def offset (α K J H u v : ℝ) : ℝ := α ^ 2 * (K * v) - α * (J * u) - H * v

/-- The only surviving term involves the derivative of the last coefficient. -/
lemma third_order {Ω r : ℝ} (hk : K t * Ω = 1)
    (hx : HasDerivAt x (u t) t) (hu : HasDerivAt u (α * Ω * v t) t)
    (hv : HasDerivAt v (-α * Ω * u t) t) (hK : HasDerivAt K (J t * Ω) t)
    (hJ : HasDerivAt J (H t * Ω) t) (hH : HasDerivAt H r t) :
    HasDerivAt (fun s => α ^ 3 * x s + offset α (K s) (J s) (H s) (u s) (v s))
      (-r * v t) t := by
  have hd := (((hK.mul hv).const_mul (α ^ 2)).sub
    ((hJ.mul hu).const_mul α)).sub (hH.mul hv)
  refine ((hx.const_mul (α ^ 3)).add hd).congr_deriv ?_
  linear_combination -α ^ 3 * u t * hk

/-!

## B. Long time estimate

-/

/-- If the three endpoint terms and the slow residual are bounded, the orbit
stays within a shrinking tube for all durations up to α². -/
lemma long_time {a b C L : ℝ} (hab : a ≤ b) (ha : 0 < α)
    (ht : b - a ≤ α ^ 2) (hl : 0 ≤ L)
    (hc : ∀ s ∈ Icc a b, |offset α (K s) (J s) (H s) (u s) (v s)| ≤ C * α ^ 2)
    (h : ∀ s ∈ Icc a b, ∃ Ω r : ℝ, K s * Ω = 1 ∧
      HasDerivAt x (u s) s ∧ HasDerivAt u (α * Ω * v s) s ∧
      HasDerivAt v (-α * Ω * u s) s ∧ HasDerivAt K (J s * Ω) s ∧
      HasDerivAt J (H s * Ω) s ∧ HasDerivAt H r s ∧ |r * v s| ≤ L) :
    |x b - x a| ≤ (2 * C + L) / α := by
  let F (s : ℝ) := α ^ 3 * x s + offset α (K s) (J s) (H s) (u s) (v s)
  have hf (s : ℝ) (hs : s ∈ Icc a b) : HasDerivAt F (deriv F s) s ∧ |deriv F s| ≤ L := by
    obtain ⟨Ω, r, hk, hx, hu, hv, hK, hJ, hH, hr⟩ := h s hs
    have hd : HasDerivAt F _ s := third_order hk hx hu hv hK hJ hH
    rw [hd.deriv]
    exact ⟨hd, by rw [neg_mul, abs_neg]; exact hr⟩
  have he : |F b - F a| ≤ L * α ^ 2 := by
    rcases hab.eq_or_lt with rfl | hlt
    · simpa using mul_nonneg hl (sq_nonneg α)
    obtain ⟨s, hs, hm⟩ := exists_hasDerivAt_eq_slope F (deriv F) hlt
      (fun z hz => (hf z hz).1.continuousAt.continuousWithinAt)
      (fun z hz => (hf z (Ioo_subset_Icc_self hz)).1)
    have hb := (hf s (Ioo_subset_Icc_self hs)).2
    rw [hm, abs_div, abs_of_pos (sub_pos.mpr hlt), div_le_iff₀ (sub_pos.mpr hlt)] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left ht hl)
  have hp := abs_le.mp (hc a (left_mem_Icc.mpr hab))
  have hq := abs_le.mp (hc b (right_mem_Icc.mpr hab))
  unfold F at he
  rw [abs_le] at he
  rw [abs_le, ← neg_div, div_le_iff₀ ha, le_div_iff₀ ha]
  constructor <;> apply (mul_le_mul_iff_left₀ (sq_pos_of_pos ha)).mp <;> linarith

end FluidDynamics.GyroConfinement
