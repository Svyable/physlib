/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.MirrorExclusion
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!

# Uniform adiabatic stability

One pair of bounds works for all trajectories in a compact slow region.

## i. Overview

Fix a spatial profile, a compact set in slow coordinates and an initial speed cap.
Conservation of energy keeps the velocities in a common compact box. Continuity
of the correction and its spatial derivative then supplies error constants before
the scale, trajectory or observation time is chosen.

The estimate applies up to any time for which the slow position stays in the
given region. It does not assume a bound on the moment change itself.

## ii. Key results

- `Motion.speed_cap` controls the coordinate norm using the initial energy.
- `uniform_windows` constructs uniform correction and leakage bounds.
- `uniform_moment` bounds the moment variation up to inverse-scale times.

## iii. Table of contents

- A. Compact phase region
- B. Uniform time windows

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics.
  [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public noncomputable section

namespace Plasma.Gyro

open Matrix Set

/-!

## A. Compact phase region

-/

variable {b : Vec → Vec} {k : Vec → ℝ} {x v : ℝ → Vec} {V : ℝ} {K : Set Vec}

/-- Convert a specific energy cap to a bound in the coordinate maximum norm. -/
lemma Motion.speed_cap (h : Motion b k x v) (hV : 0 ≤ V) (hv : v 0 ⬝ᵥ v 0 ≤ V ^ 2)
    (s : ℝ) : ‖v s‖ ≤ V := by
  have he := (h.energy_eq s).trans_le hv
  rw [vec3_dotProduct] at he
  apply (pi_norm_le_iff_of_nonneg hV).mpr
  intro i
  rw [Real.norm_eq_abs]
  apply le_of_sq_le_sq _ hV
  rw [sq_abs]
  fin_cases i
  · change v s 0 ^ 2 ≤ V ^ 2
    nlinarith [sq_nonneg (v s 1), sq_nonneg (v s 2)]
  · change v s 1 ^ 2 ≤ V ^ 2
    nlinarith [sq_nonneg (v s 0), sq_nonneg (v s 2)]
  · change v s 2 ^ 2 ≤ V ^ 2
    nlinarith [sq_nonneg (v s 0), sq_nonneg (v s 1)]

/-- Field data sufficient to bound the explicit correction uniformly on compact sets. -/
structure Profile (b : Vec → Vec) (k : Vec → ℝ) : Prop where
  /-- The correction has a continuous phase-space derivative. -/
  smooth : ContDiff ℝ 1 (Function.uncurry (correction b k))
  /-- Regularity and differential geometry of the field. -/
  regular : ∀ z w, RegularAt b k z w

private lemma leakage_continuous (h : Profile b k) :
    Continuous (Function.uncurry (leakage b k)) := by
  have hp : Continuous (fun p : Vec × Vec => (p, (p.2, (0 : Vec)))) :=
    continuous_id.prodMk (continuous_snd.prodMk continuous_const)
  exact (h.smooth.continuous_fderiv_apply one_ne_zero).comp hp

/-!

## B. Uniform time windows

-/

/-- The bounds precede the choice of trajectory and the scale parameter. -/
lemma uniform_windows (h : Profile b k) (hK : IsCompact K) (hV : 0 ≤ V) :
    ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧ ∀ (ε T S : ℝ) (x v : ℝ → Vec), 0 < ε → ε * T ≤ S →
      Motion (b ∘ dilation ε) (k ∘ dilation ε) x v → v 0 ⬝ᵥ v 0 ≤ V ^ 2 →
      (∀ s ∈ Icc 0 T, dilation ε (x s) ∈ K) → Window b k ε x v T S C L := by
  have hp := hK.prod (isCompact_closedBall (0 : Vec) V)
  obtain ⟨C, hc⟩ := hp.exists_bound_of_continuousOn h.smooth.continuous.continuousOn
  obtain ⟨L, hl⟩ := hp.exists_bound_of_continuousOn (leakage_continuous h).continuousOn
  refine ⟨max C 0, max L 0, le_max_right _ _, le_max_right _ _, ?_⟩
  intro ε T S x v hε hs ho hv hx
  have hm (s : ℝ) (ht : s ∈ Icc 0 T) :
      (dilation ε (x s), v s) ∈ K ×ˢ Metric.closedBall (0 : Vec) V :=
    ⟨hx s ht, by simpa only [Metric.mem_closedBall, dist_zero_right] using
      ho.speed_cap hV hv s⟩
  refine ⟨hε, hs, ho, fun _ _ => h.regular _ _, ?_, le_max_right _ _, ?_⟩
  · intro s ht
    rw [← Real.norm_eq_abs]
    exact (hc _ (hm s ht)).trans (le_max_left _ _)
  · intro s ht
    rw [← Real.norm_eq_abs]
    exact (hl _ (hm s (Ico_subset_Icc_self ht))).trans (le_max_left _ _)

/-- Uniform linear accuracy on a fixed slow horizon, over all admissible trajectories. -/
lemma uniform_moment (h : Profile b k) (hK : IsCompact K) (hV : 0 ≤ V)
    {S : ℝ} (hs : 0 ≤ S) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (ε T : ℝ) (x v : ℝ → Vec), 0 < ε → ε * T ≤ S →
      Motion (b ∘ dilation ε) (k ∘ dilation ε) x v → v 0 ⬝ᵥ v 0 ≤ V ^ 2 →
      (∀ s ∈ Icc 0 T, dilation ε (x s) ∈ K) → ∀ t ∈ Icc 0 T,
      |moment b k (dilation ε (x t)) (v t) - moment b k (dilation ε (x 0)) (v 0)| ≤ ε * A := by
  obtain ⟨C, L, hc, hl, hw⟩ := uniform_windows h hK hV
  refine ⟨2 * C + L * S, add_nonneg (mul_nonneg zero_le_two hc) (mul_nonneg hl hs), ?_⟩
  intro ε T x v hε ht ho hv hx t hmem
  exact (hw ε T S x v hε ht ho hv hx).moment_error hmem

end Plasma.Gyro
