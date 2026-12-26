/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.FluidDynamics.GalerkinLimit
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith

/-!

# Strong convergence and the nonlinear Elsasser limit

Summable tails permit passage through both the transport series and the time integral.

## i. Overview

The truncations use a single tensor restricted to the first n modes. Coordinate
convergence on the time interval and a common summable bound on squared coefficients
give strong convergence at each time. For each tested mode we separately require a
summable majorant on the interacting pairs, uniform in time and truncation.
This yields the integral evolution equation with the actual infinite quadratic
transport. The result concerns a countable mode representation and does not supply
regularity estimates for a particular spatial basis.

## ii. Key results

- `FluidDynamics.Elsasser.strong_limit` gives convergence in squared norm.
- `FluidDynamics.Elsasser.integral_limit` passes both nonlinear equations to the limit.

## iii. Table of contents

- A. Strong convergence
- B. Quadratic transport
- C. Integral evolution

## iv. References

* H. Goedbloed, R. Keppens and S. Poedts, Magnetohydrodynamics of Laboratory
  and Astrophysical Plasmas. [ref: goedbloed_keppens_poedts_2019]
-/

@[expose] public noncomputable section

namespace FluidDynamics.Elsasser

open Set Filter MeasureTheory
open scoped Topology

/-!

## A. Strong convergence

-/

/-- Pointwise convergence under a summable energy envelope gives genuine squared
norm convergence, with each error series summable. -/
lemma strong_limit {x : ℕ → ℕ → ℝ} {X M : ℕ → ℝ} (hm : Summable M)
    (hb : ∀ n i, x n i ^ 2 ≤ M i) (hx : ∀ i, Tendsto (fun n => x n i) atTop (𝓝 (X i))) :
    (∀ n, Summable (fun i => (x n i - X i) ^ 2)) ∧
      Tendsto (fun n => ∑' i, (x n i - X i) ^ 2) atTop (𝓝 0) := by
  have h (n i : ℕ) : ‖(x n i - X i) ^ 2‖ ≤ 4 * M i := by
    have hl := le_of_tendsto ((hx i).pow 2) (Eventually.of_forall fun k => hb k i)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [hb n i, sq_nonneg (x n i + X i)]
  refine ⟨fun n => (hm.mul_left 4).of_norm_bounded (h n), ?_⟩
  have ht (i : ℕ) : Tendsto (fun n => (x n i - X i) ^ 2) atTop (𝓝 0) := by
    simpa using ((hx i).sub_const (X i)).pow 2
  simpa using tendsto_tsum_of_dominated_convergence (f := fun n i => (x n i - X i) ^ 2)
    (g := fun _ => 0) (hm.mul_left 4) ht (Eventually.of_forall h)

/-!

## B. Quadratic transport

-/

/-- Restrict all three indices of the transport tensor. -/
def truncate (T : ℕ → ℕ → ℕ → ℝ) (n : ℕ) (k i j : Fin n) : ℝ := T k i j

/-- One interaction, indexed by the advecting and transported modes. -/
def pairTerm (T : ℕ → ℕ → ℕ → ℝ) (y x : ℕ → ℝ) (i : ℕ) (p : ℕ × ℕ) : ℝ :=
  y p.1 * (T p.1 i p.2 * x p.2)

/-- Countable transport at a tested mode. -/
def series (T : ℕ → ℕ → ℕ → ℝ) (y x : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑' p, pairTerm T y x i p

/-- Zero extension recovers exactly the original finite transport. -/
lemma series_pad (T : ℕ → ℕ → ℕ → ℝ) {n : ℕ} (y x : Fin n → ℝ) (i : Fin n) :
    series T (pad y) (pad x) i = transport (truncate T n) y x i := by
  unfold series
  rw [tsum_eq_sum (s := Finset.range n ×ˢ Finset.range n), Finset.sum_product]
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Fin.sum_univ_eq_sum_range]
    simp [pairTerm, pad, truncate, action, Finset.mul_sum]
  · intro p hp
    by_cases h : p.1 < n
    · have hj : ¬p.2 < n := fun hj => hp (Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr h, Finset.mem_range.mpr hj⟩)
      simp [pairTerm, pad, hj]
    · simp [pairTerm, pad, h]

variable {T : ℕ → ℕ → ℕ → ℝ} {a b : ℝ}
  {x y : (n : ℕ) → ℝ → Fin n → ℝ} {X Y : ℝ → ℕ → ℝ}

/-- A common summable interaction envelope for one tested mode. -/
def DominatedPairs (T : ℕ → ℕ → ℕ → ℝ) (y x : (n : ℕ) → ℝ → Fin n → ℝ)
    (a b : ℝ) (i : ℕ) : Prop :=
  ∃ M : ℕ × ℕ → ℝ, Summable M ∧ ∀ n, ∀ t ∈ Icc a b, ∀ p,
    ‖pairTerm T (pad (y n t)) (pad (x n t)) i p‖ ≤ M p

/-- Convergence on each fixed coordinate, including both endpoints. -/
def Modes (x : (n : ℕ) → ℝ → Fin n → ℝ) (X : ℝ → ℕ → ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, ∀ i, Tendsto (fun n => pad (x n t) i) atTop (𝓝 (X t i))

/-!

## C. Integral evolution

-/

/-- Absolute summability at each time and the integrable transport balance. -/
def Balance (T : ℕ → ℕ → ℕ → ℝ) (X Y : ℝ → ℕ → ℝ) (a b : ℝ) (i : ℕ) : Prop :=
  (∀ t ∈ Icc a b, Summable (pairTerm T (Y t) (X t) i)) ∧
    IntegrableOn (fun t => series T (Y t) (X t) i) (Ioc a b) ∧
    X b i - X a i = ∫ t in Ioc a b, series T (Y t) (X t) i

private lemma one_limit (hab : a ≤ b)
    (h : ∀ n, ∀ t ∈ Icc a b, Evolves (truncate T n) (x n) (y n) t)
    (hx : Modes x X a b) (hy : Modes y Y a b) (i : ℕ) (hm : DominatedPairs T y x a b i) :
    Balance T X Y a b i := by
  obtain ⟨M, hs, hb⟩ := hm
  let F (n : ℕ) (t : ℝ) := series T (pad (y n t)) (pad (x n t)) i
  have hc (n : ℕ) (hn : i < n) : ContinuousOn (F n) (Icc a b) := by
    have he : F n = fun t => transport (truncate T n) (y n t) (x n t) ⟨i, hn⟩ :=
      funext fun t => series_pad T _ _ ⟨i, hn⟩
    rw [he]
    unfold transport action
    refine continuousOn_finsetSum _ fun k _ => ContinuousOn.mul
      (fun t ht => ((h n t ht).2 k).continuousAt.continuousWithinAt) ?_
    exact continuousOn_finsetSum _ fun j _ => continuousOn_const.mul
      (fun t ht => ((h n t ht).1 j).continuousAt.continuousWithinAt)
  have hp (t : ℝ) (hu : t ∈ Icc a b) (p : ℕ × ℕ) :
      Tendsto (fun n => pairTerm T (pad (y n t)) (pad (x n t)) i p)
        atTop (𝓝 (pairTerm T (Y t) (X t) i p)) :=
    (hy t hu p.1).mul ((hx t hu p.2).const_mul _)
  have hlim (t : ℝ) (hu : t ∈ Icc a b) :
      Tendsto (fun n => F n t) atTop (𝓝 (series T (Y t) (X t) i)) :=
    tendsto_tsum_of_dominated_convergence
      (f := fun n => pairTerm T (pad (y n t)) (pad (x n t)) i)
      (g := pairTerm T (Y t) (X t) i) hs (hp t hu)
      (Eventually.of_forall fun n => hb n t hu)
  have hbound (n : ℕ) (t : ℝ) (hu : t ∈ Icc a b) : ‖F n t‖ ≤ ∑' p, M p := by
    have hd := hb n t hu
    have hi := (hs.of_norm_bounded hd).norm
    exact (norm_tsum_le_tsum_norm hi).trans (hi.tsum_le_tsum hd hs)
  have hmeas (n : ℕ) (hn : i < n) :
      AEStronglyMeasurable (F n) (volume.restrict (Ioc a b)) :=
    ((hc n hn).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  refine ⟨fun t hu => hs.of_norm_bounded (fun p => le_of_tendsto (hp t hu p).norm
    (Eventually.of_forall fun n => hb n t hu p)), ?_, ?_⟩
  · refine Integrable.mono' (integrable_const (∑' p, M p))
      (aestronglyMeasurable_of_tendsto_ae atTop (f := fun n : ℕ => F (n + (i + 1)))
        (fun n => hmeas _ (by omega)) ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (hlim t (Ioc_subset_Icc_self ht)).comp (tendsto_add_atTop_nat _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hu := Ioc_subset_Icc_self ht
      exact le_of_tendsto (hlim t hu).norm (Eventually.of_forall fun n => hbound n t hu)
  have ht : Tendsto (fun n => ∫ t in Ioc a b, F n t) atTop
      (𝓝 (∫ t in Ioc a b, series T (Y t) (X t) i)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => ∑' p, M p) ?_ ?_
      (integrable_const _) ?_
    · exact (eventually_gt_atTop i).mono hmeas
    · filter_upwards with n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hu
      exact hbound n t (Ioc_subset_Icc_self hu)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hu
      exact hlim t (Ioc_subset_Icc_self hu)
  apply tendsto_nhds_unique_of_eventuallyEq
    ((hx b (right_mem_Icc.mpr hab) i).sub (hx a (left_mem_Icc.mpr hab) i)) ht
  filter_upwards [eventually_gt_atTop i] with n hn
  have hd (t : ℝ) (ht : t ∈ Set.uIcc a b) :
      HasDerivAt (fun s => pad (x n s) i) (F n t) t := by
    rw [Set.uIcc_of_le hab] at ht
    have he : F n t = transport (truncate T n) (y n t) (x n t) ⟨i, hn⟩ :=
      series_pad T _ _ ⟨i, hn⟩
    rw [he]
    simpa only [pad, dite_eq_left hn] using (h n t ht).1 ⟨i, hn⟩
  rw [← intervalIntegral.integral_of_le hab]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hab]; exact hc n hn))).symm

/-- Both infinite quadratic transport laws on the interval. Apply on subintervals
to obtain evolution between arbitrary times. -/
lemma integral_limit (hab : a ≤ b)
    (h : ∀ n, ∀ t ∈ Icc a b, Evolves (truncate T n) (x n) (y n) t)
    (hx : Modes x X a b) (hy : Modes y Y a b)
    (hp : ∀ i, DominatedPairs T y x a b i) (hq : ∀ i, DominatedPairs T x y a b i) (i : ℕ) :
    Balance T X Y a b i ∧ Balance T Y X a b i :=
  ⟨one_limit hab h hx hy i (hp i), one_limit hab
    (fun n t ht => ⟨(h n t ht).2, (h n t ht).1⟩) hy hx i (hq i)⟩

end FluidDynamics.Elsasser
