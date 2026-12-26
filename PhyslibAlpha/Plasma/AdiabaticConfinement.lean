/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.SolenoidalProfile
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!

# Adiabatic confinement from initial data

Choose the magnetic mirror threshold before choosing the Lorentz trajectory.

## i. Overview

A speed cap and an initial position bound in slow coordinates give a common
compact set for the observation interval. For a smooth field the moment error
on this set is bounded by a constant times ε. The constant is independent of
the particle, scale and elapsed time within the chosen slow horizon.

Consequently, a fixed positive gap in the mirror inequality excludes the high
field region for every sufficiently small positive ε. The forbidden region can
be chosen after the scale threshold. Existence of the classical trajectory
is assumed throughout.

## ii. Key results

- `Motion.slow_position` constructs the common region from energy conservation.
- `solenoidal_stability` gives the uniform inverse-time estimate.
- `uniform_exclusion` gives a common scale threshold for a fixed mirror gap.

## iii. Table of contents

- A. Accessible region
- B. Stability and magnetic exclusion

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics.
  [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public noncomputable section

namespace Plasma.Gyro

open Matrix Set

/-!

## A. Accessible region

-/

variable {B b : Vec → Vec} {k : Vec → ℝ} {R V S : ℝ}

/-- The velocity bound controls the slow position for the entire observation window. -/
lemma Motion.slow_position {ε : ℝ} {x v : ℝ → Vec} (h : Motion b k x v)
    (hV : 0 ≤ V) (hv : v 0 ⬝ᵥ v 0 ≤ V ^ 2) (hε : 0 < ε)
    (hx : ‖dilation ε (x 0)‖ ≤ R) {t : ℝ} (ht : 0 ≤ t) (hs : ε * t ≤ S) :
    ‖dilation ε (x t)‖ ≤ R + V * S := by
  have he := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := t)
    (fun s _ => (h.position s).hasDerivWithinAt) (fun s _ => h.speed_cap hV hv s)
    t (right_mem_Icc.mpr ht)
  rw [sub_zero] at he
  have hd : ‖dilation ε (x t - x 0)‖ ≤ V * S := by
    change ‖ε • (x t - x 0)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    exact (mul_le_mul_of_nonneg_left he hε.le).trans
      (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hs hV)
  have hsum := (norm_add_le (dilation ε (x 0)) (dilation ε (x t - x 0))).trans
    (add_le_add hx hd)
  rwa [← map_add, show x 0 + (x t - x 0) = x t by abel] at hsum

/-!

## B. Stability and magnetic exclusion

-/

variable (hb : ContDiff ℝ 2 b) (hk : ContDiff ℝ 2 k) (hu : ∀ z, b z ⬝ᵥ b z = 1)
    (hB : Differentiable ℝ B) (hdiv : ∀ z, jacTrace (fderiv ℝ B z) = 0)
    (hf : b = k • B) (hV : 0 ≤ V) (hs : 0 ≤ S)

include hb hk hu hB hdiv hf hV hs

/-- Uniform linear accuracy for every admissible initial condition up to time `S / ε`. -/
lemma solenoidal_stability (R : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (ε : ℝ) (x v : ℝ → Vec), 0 < ε →
      Motion (b ∘ dilation ε) (k ∘ dilation ε) x v → v 0 ⬝ᵥ v 0 ≤ V ^ 2 →
      ‖dilation ε (x 0)‖ ≤ R → ∀ t : ℝ, 0 ≤ t → ε * t ≤ S →
      |moment b k (dilation ε (x t)) (v t) - moment b k (dilation ε (x 0)) (v 0)| ≤ ε * A := by
  have hp := Profile.of_solenoidal hb hk hu hB hdiv hf
  obtain ⟨A, ha, h⟩ := uniform_moment hp (isCompact_closedBall (0 : Vec) (R + V * S)) hV hs
  refine ⟨A, ha, ?_⟩
  intro ε x v hε ho hv hx t ht he
  refine h ε t x v hε he ho hv ?_ t (right_mem_Icc.mpr ht)
  intro s hm
  rw [Metric.mem_closedBall, dist_zero_right]
  exact ho.slow_position hV hv hε hx hm.1 ((mul_le_mul_of_nonneg_left hm.2 hε.le).trans he)

/-- Given a fixed mirror gap, a single scale threshold works for all particles and
all forbidden sets in the slow coordinate. No exit-time assumption is needed. -/
lemma uniform_exclusion (R : ℝ) (hp : ∀ z, 0 < k z) {gap : ℝ} (hg : 0 < gap) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (ε : ℝ) (x v : ℝ → Vec) (D : Set Vec), 0 < ε → ε < ε₀ →
      Motion (b ∘ dilation ε) (k ∘ dilation ε) x v → v 0 ⬝ᵥ v 0 ≤ V ^ 2 →
      ‖dilation ε (x 0)‖ ≤ R →
      (∀ z ∈ D, k z * (v 0 ⬝ᵥ v 0) + gap ≤ 2 * moment b k (dilation ε (x 0)) (v 0)) →
      ∀ t : ℝ, 0 ≤ t → ε * t ≤ S → dilation ε (x t) ∉ D := by
  obtain ⟨A, ha, h⟩ := solenoidal_stability hb hk hu hB hdiv hf hV hs R
  have hd : 0 < 2 * (A + 1) := by linarith
  refine ⟨gap / (2 * (A + 1)), div_pos hg hd, ?_⟩
  intro ε x v D hε he ho hv hx hw t ht hT hz
  have hsmall := (lt_div_iff₀ hd).mp he
  have hl := (abs_le.mp (h ε x v hε ho hv hx t ht hT)).1
  have hm := hw _ hz
  have hn := mul_nonneg (hp (dilation ε (x t))).le
    (sq_nonneg (v t ⬝ᵥ b (dilation ε (x t))))
  unfold moment at hl hm
  rw [ho.energy_eq t] at hl
  linarith

end Plasma.Gyro
