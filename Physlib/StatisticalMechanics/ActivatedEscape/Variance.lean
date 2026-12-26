/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.StatisticalMechanics.ActivatedEscape.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!

# Variance price for activated escape kinetics

## i. Overview

For a finite independent-channel screening model, a compact inverse
temperature interval gives explicit lower and upper curvature bounds.
The hazard penalty of a fluctuating schedule is trapped between those
curvatures times one half of its duration-weighted variance. This also
gives two-sided bounds on its exact survival ratio.

## ii. Key results

* `ActivatedEscape.hasDerivAt_escapeRateSlope`: exact rate curvature.
* `ActivatedEscape.hazardGap_lower` and `ActivatedEscape.hazardGap_upper`:
  two-sided variance price.
* `ActivatedEscape.scheduleSurvival_div_constant`: exact survival-ratio identity.
* `ActivatedEscape.survival_ratio_bounds`: variance-priced survival loss.
* `ActivatedEscape.tendsto_symmetricHazardGap`: sharp local coefficient.

## iii. Table of contents

- A. Curvature and adjusted convexity
- B. Exact hazard and variance
- C. Survival ratio

## iv. References

* IUPAC Gold Book, Arrhenius equation, https://doi.org/10.1351/goldbook.A00446.
* Standard strong-convexity and Jensen inequalities.

-/

@[expose] public section

namespace ActivatedEscape

open Real Set Filter
open scoped BigOperators Topology

variable {ι η : Type} [Fintype ι] [Fintype η]

/-! ## A. Curvature and adjusted convexity -/

/-- First derivative of the total activated escape rate. -/
noncomputable def escapeRateSlope (E ν : ι → ℝ) (x : ℝ) : ℝ :=
  ∑ j, ν j * (-E j) * Real.exp (-E j*x)

/-- Second derivative of the total activated escape rate. -/
noncomputable def escapeRateCurvature (E ν : ι → ℝ) (x : ℝ) : ℝ :=
  ∑ j, ν j * (E j)^2 * Real.exp (-E j*x)

lemma hasDerivAt_escapeRate (E ν : ι → ℝ) (x : ℝ) :
    HasDerivAt (escapeRate E ν) (escapeRateSlope E ν x) x := by
  unfold escapeRate escapeRateSlope
  refine HasDerivAt.fun_sum fun j _ => ?_
  have h : HasDerivAt (fun y : ℝ => -E j*y) (-E j) x := by
    simpa using (hasDerivAt_id x).const_mul (-E j)
  convert h.exp.const_mul (ν j) using 1
  ring

lemma hasDerivAt_escapeRateSlope (E ν : ι → ℝ) (x : ℝ) :
    HasDerivAt (escapeRateSlope E ν) (escapeRateCurvature E ν x) x := by
  unfold escapeRateSlope escapeRateCurvature
  refine HasDerivAt.fun_sum fun j _ => ?_
  have h : HasDerivAt (fun y : ℝ => -E j*y) (-E j) x := by
    simpa using (hasDerivAt_id x).const_mul (-E j)
  convert h.exp.const_mul (ν j*(-E j)) using 1
  ring

/-- For nonnegative barriers and attempt rates, curvature is decreasing
in inverse temperature. Endpoints therefore bound the entire interval. -/
lemma escapeRateCurvature_antitone (E ν : ι → ℝ)
    (hE : ∀ j, 0 ≤ E j) (hν : ∀ j, 0 ≤ ν j) :
    Antitone (escapeRateCurvature E ν) := by
  intro x y hxy
  unfold escapeRateCurvature
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hxy (neg_nonpos.mpr (hE j))))
    (mul_nonneg (hν j) (sq_nonneg _))

/-- One active nonzero barrier makes the curvature strictly positive. -/
lemma escapeRateCurvature_pos (E ν : ι → ℝ) (hν : ∀ j, 0 ≤ ν j)
    (hactive : ∃ j, 0 < ν j ∧ E j ≠ 0) (x : ℝ) :
    0 < escapeRateCurvature E ν x := by
  obtain ⟨j,hj,hE⟩ := hactive
  have hterm : 0 < ν j * (E j)^2 * Real.exp (-E j*x) :=
    mul_pos (mul_pos hj (sq_pos_of_ne_zero hE)) (Real.exp_pos _)
  unfold escapeRateCurvature
  exact hterm.trans_le (Finset.single_le_sum
    (f := fun i => ν i*(E i)^2*Real.exp (-E i*x))
    (fun i _ => mul_nonneg (mul_nonneg (hν i) (sq_nonneg _)) (Real.exp_pos _).le)
    (Finset.mem_univ j))

private lemma hasDerivAt_adjustedRate (E ν : ι → ℝ) (m x : ℝ) :
    HasDerivAt (fun y => escapeRate E ν y - (m/2)*y^2)
      (escapeRateSlope E ν x - m*x) x := by
  have hq : HasDerivAt (fun y : ℝ => (m/2)*y^2) (m*x) x := by
    have hd : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
      simpa using (hasDerivAt_id x).fun_pow 2
    convert hd.const_mul (m/2) using 1
    ring
  exact (hasDerivAt_escapeRate E ν x).sub hq

private lemma hasDerivAt_adjustedSlope (E ν : ι → ℝ) (m x : ℝ) :
    HasDerivAt (fun y => escapeRateSlope E ν y - m*y)
      (escapeRateCurvature E ν x - m) x := by
  have hq : HasDerivAt (fun y : ℝ => m*y) m x := by
    simpa using (hasDerivAt_id x).const_mul m
  exact (hasDerivAt_escapeRateSlope E ν x).sub hq

/-- Subtracting half the lower endpoint curvature tariff times x²
leaves a convex function on the compact interval. -/
lemma adjustedRate_convex (E ν : ι → ℝ) (L U : ℝ)
    (hE : ∀ j, 0 ≤ E j) (hν : ∀ j, 0 ≤ ν j) :
    ConvexOn ℝ (Icc L U)
      (fun x => escapeRate E ν x - (escapeRateCurvature E ν U/2)*x^2) := by
  let m := escapeRateCurvature E ν U
  have hc : Differentiable ℝ (fun y => escapeRate E ν y - (m/2)*y^2) :=
    fun x => (hasDerivAt_adjustedRate E ν m x).differentiableAt
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc L U) hc.continuous.continuousOn
    (fun x _ => (hasDerivAt_adjustedRate E ν m x).hasDerivWithinAt)
    (fun x _ => (hasDerivAt_adjustedSlope E ν m x).hasDerivWithinAt) ?_
  intro x hx
  have hx' : x ∈ Icc L U := interior_subset hx
  exact sub_nonneg.mpr (escapeRateCurvature_antitone E ν hE hν hx'.2)

/-- Subtracting half the upper curvature tariff times x²
leaves a concave function on the compact interval. -/
lemma adjustedRate_concave (E ν : ι → ℝ) (L U : ℝ)
    (hE : ∀ j, 0 ≤ E j) (hν : ∀ j, 0 ≤ ν j) :
    ConcaveOn ℝ (Icc L U)
      (fun x => escapeRate E ν x - (escapeRateCurvature E ν L/2)*x^2) := by
  let m := escapeRateCurvature E ν L
  have hc : Differentiable ℝ (fun y => escapeRate E ν y - (m/2)*y^2) :=
    fun x => (hasDerivAt_adjustedRate E ν m x).differentiableAt
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc L U) hc.continuous.continuousOn
    (fun x _ => (hasDerivAt_adjustedRate E ν m x).hasDerivWithinAt)
    (fun x _ => (hasDerivAt_adjustedSlope E ν m x).hasDerivWithinAt) ?_
  intro x hx
  have hx' : x ∈ Icc L U := interior_subset hx
  exact sub_nonpos.mpr (escapeRateCurvature_antitone E ν hE hν hx'.1)

/-! ## B. Exact hazard and variance -/

/-- Difference between the average escape rate of a schedule and the
constant-rate reference at its mean inverse temperature. -/
noncomputable def hazardGap (E ν : ι → ℝ) (x weight : η → ℝ) : ℝ :=
  (∑ i, weight i * escapeRate E ν (x i)) -
    escapeRate E ν (meanInverseTemperature weight x)

/-- The second moment minus the square of the duration-weighted mean. -/
noncomputable def inverseTemperatureVariance (x weight : η → ℝ) : ℝ :=
  (∑ i, weight i * (x i)^2) - (meanInverseTemperature weight x)^2

/-- Exact centered representation of the variance. -/
lemma inverseTemperatureVariance_eq_centered (x weight : η → ℝ)
    (hw1 : ∑ i, weight i = 1) :
    inverseTemperatureVariance x weight =
      ∑ i, weight i * (x i - meanInverseTemperature weight x)^2 := by
  let μ := meanInverseTemperature weight x
  change (∑ i, weight i*(x i)^2) - μ^2 = ∑ i, weight i*(x i-μ)^2
  calc
    (∑ i, weight i*(x i)^2) - μ^2 =
        (∑ i, weight i*(x i)^2) - 2*μ*μ + μ^2 := by ring
    _ = ∑ i, (weight i*(x i)^2 - (2*μ)*(weight i*x i) + weight i*μ^2) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hw1, one_mul]
      rfl
    _ = ∑ i, weight i*(x i-μ)^2 :=
      Finset.sum_congr rfl fun i _ => by ring

lemma inverseTemperatureVariance_nonneg (x weight : η → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hw1 : ∑ i, weight i = 1) :
    0 ≤ inverseTemperatureVariance x weight := by
  rw [inverseTemperatureVariance_eq_centered x weight hw1]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

/-- Lower curvature prices each unit of variance in the hazard gap. -/
lemma hazardGap_lower (E ν : ι → ℝ) (x weight : η → ℝ) (L U : ℝ)
    (hE : ∀ j, 0 ≤ E j) (hν : ∀ j, 0 ≤ ν j)
    (hw : ∀ i, 0 ≤ weight i) (hw1 : ∑ i, weight i = 1)
    (hx : ∀ i, x i ∈ Icc L U) :
    (escapeRateCurvature E ν U/2)*inverseTemperatureVariance x weight ≤
      hazardGap E ν x weight := by
  let m := escapeRateCurvature E ν U/2
  have h := (adjustedRate_convex E ν L U hE hν).map_sum_le
    (t := Finset.univ) (w := weight) (p := x) (fun i _ => hw i) hw1
    (fun i _ => hx i)
  simp only [smul_eq_mul] at h
  change escapeRate E ν (meanInverseTemperature weight x) -
      m*(meanInverseTemperature weight x)^2 ≤
        ∑ i, weight i*(escapeRate E ν (x i)-m*(x i)^2) at h
  have hs : (∑ i, weight i*(m*(x i)^2)) = m*∑ i, weight i*(x i)^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [mul_sub, Finset.sum_sub_distrib, hs] at h
  change m*((∑ i, weight i*(x i)^2)-(meanInverseTemperature weight x)^2) ≤
    (∑ i, weight i*escapeRate E ν (x i))-escapeRate E ν (meanInverseTemperature weight x)
  linarith

/-- Upper curvature prices the same variance from above. -/
lemma hazardGap_upper (E ν : ι → ℝ) (x weight : η → ℝ) (L U : ℝ)
    (hE : ∀ j, 0 ≤ E j) (hν : ∀ j, 0 ≤ ν j)
    (hw : ∀ i, 0 ≤ weight i) (hw1 : ∑ i, weight i = 1)
    (hx : ∀ i, x i ∈ Icc L U) :
    hazardGap E ν x weight ≤
      (escapeRateCurvature E ν L/2)*inverseTemperatureVariance x weight := by
  let m := escapeRateCurvature E ν L/2
  have h := (adjustedRate_concave E ν L U hE hν).le_map_sum
    (t := Finset.univ) (w := weight) (p := x) (fun i _ => hw i) hw1
    (fun i _ => hx i)
  simp only [smul_eq_mul] at h
  change (∑ i, weight i*(escapeRate E ν (x i)-m*(x i)^2)) ≤
    escapeRate E ν (meanInverseTemperature weight x) -
      m*(meanInverseTemperature weight x)^2 at h
  have hs : (∑ i, weight i*(m*(x i)^2)) = m*∑ i, weight i*(x i)^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [mul_sub, Finset.sum_sub_distrib, hs] at h
  change (∑ i, weight i*escapeRate E ν (x i))-escapeRate E ν (meanInverseTemperature weight x) ≤
    m*((∑ i, weight i*(x i)^2)-(meanInverseTemperature weight x)^2)
  linarith

/-- Exact small-fluctuation bracket for two equally weighted intervals,
centered at β with opposite displacement h. Their variance is h². -/
lemma symmetricHazardGap_bounds (E ν : ι → ℝ) (β h : ℝ) (hh : 0 < h)
    (hE : ∀ j, 0 ≤ E j) (hν : ∀ j, 0 ≤ ν j) :
    escapeRateCurvature E ν (β+h)/2 ≤
      ((escapeRate E ν (β-h)+escapeRate E ν (β+h))/2-escapeRate E ν β)/h^2 ∧
    ((escapeRate E ν (β-h)+escapeRate E ν (β+h))/2-escapeRate E ν β)/h^2 ≤
      escapeRateCurvature E ν (β-h)/2 := by
  let x : Fin 2 → ℝ := fun i => if i=0 then β-h else β+h
  let w : Fin 2 → ℝ := fun _=>1/2
  have hw : ∀ i, 0≤w i := by intro i; norm_num [w]
  have hw1 : ∑ i, w i=1 := by norm_num [w, Fin.sum_univ_two]
  have hx : ∀ i, x i∈Icc (β-h) (β+h) := by
    intro i
    by_cases hi : i=0
    · rw [show x i=β-h by simp [x,hi]]
      exact ⟨le_rfl,by linarith⟩
    · rw [show x i=β+h by simp [x,hi]]
      exact ⟨by linarith,le_rfl⟩
  have hm : meanInverseTemperature w x=β := by
    norm_num [meanInverseTemperature,w,x,Fin.sum_univ_two]
    ring
  have hvar : inverseTemperatureVariance x w=h^2 := by
    rw [inverseTemperatureVariance,hm]
    norm_num [w,x,Fin.sum_univ_two]
    ring
  have hg : hazardGap E ν x w =
      (escapeRate E ν (β-h)+escapeRate E ν (β+h))/2-escapeRate E ν β := by
    rw [hazardGap,hm]
    norm_num [w,x,Fin.sum_univ_two]
    ring
  have hl := hazardGap_lower E ν x w (β-h) (β+h) hE hν hw hw1 hx
  have hu := hazardGap_upper E ν x w (β-h) (β+h) hE hν hw hw1 hx
  rw [hvar,hg] at hl hu
  exact ⟨(le_div_iff₀ (sq_pos_of_pos hh)).mpr hl,
    (div_le_iff₀ (sq_pos_of_pos hh)).mpr hu⟩

/-- The sharp local variance price is half the curvature, as a genuine
right-hand limit of the symmetric two-interval hazard gap. -/
lemma tendsto_symmetricHazardGap (E ν : ι → ℝ) (β : ℝ)
    (hE : ∀ j, 0 ≤ E j) (hν : ∀ j, 0 ≤ ν j) :
    Filter.Tendsto (fun h : ℝ =>
      ((escapeRate E ν (β-h)+escapeRate E ν (β+h))/2-escapeRate E ν β)/h^2)
      (𝓝[>] (0 : ℝ)) (𝓝 (escapeRateCurvature E ν β/2)) := by
  have hc : Continuous (escapeRateCurvature E ν) := by
    unfold escapeRateCurvature
    fun_prop
  have hcl : Continuous (fun h : ℝ => escapeRateCurvature E ν (β+h)/2) :=
    (hc.comp (continuous_const.add continuous_id)).div_const 2
  have hcu : Continuous (fun h : ℝ => escapeRateCurvature E ν (β-h)/2) :=
    (hc.comp (continuous_const.sub continuous_id)).div_const 2
  have hl : Filter.Tendsto (fun h : ℝ => escapeRateCurvature E ν (β+h)/2)
      (𝓝 (0 : ℝ)) (𝓝 (escapeRateCurvature E ν β/2)) := by
    simpa only [add_zero] using (hcl.continuousAt (x := 0)).tendsto
  have hu : Filter.Tendsto (fun h : ℝ => escapeRateCurvature E ν (β-h)/2)
      (𝓝 (0 : ℝ)) (𝓝 (escapeRateCurvature E ν β/2)) := by
    simpa only [sub_zero] using (hcu.continuousAt (x := 0)).tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hl.mono_left nhdsWithin_le_nhds) (hu.mono_left nhdsWithin_le_nhds) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact (symmetricHazardGap_bounds E ν β h hh hE hν).1
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact (symmetricHazardGap_bounds E ν β h hh hE hν).2

/-! ## C. Survival ratio -/

/-- The survival loss is exactly the exponential of minus duration
times the hazard gap, without an inequality or linear approximation. -/
lemma scheduleSurvival_div_constant (E ν : ι → ℝ) (x weight : η → ℝ)
    (duration : ℝ) :
    scheduleSurvival E ν x (fun i => duration*weight i) /
      survival E ν (meanInverseTemperature weight x) duration =
        Real.exp (-duration*hazardGap E ν x weight) := by
  rw [scheduleSurvival_eq_exp, survival, ← Real.exp_sub]
  have he : (∑ i, duration*weight i*escapeRate E ν (x i)) =
      duration*∑ i, weight i*escapeRate E ν (x i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he, hazardGap]
  congr 1
  ring

/-- Two-sided variance price, in exact exponential survival units. -/
lemma survival_ratio_bounds (E ν : ι → ℝ) (x weight : η → ℝ) (L U duration : ℝ)
    (hd : 0 ≤ duration) (hE : ∀ j, 0 ≤ E j) (hν : ∀ j, 0 ≤ ν j)
    (hw : ∀ i, 0 ≤ weight i) (hw1 : ∑ i, weight i = 1)
    (hx : ∀ i, x i ∈ Icc L U) :
    Real.exp (-duration*((escapeRateCurvature E ν L/2)*inverseTemperatureVariance x weight))
      ≤ scheduleSurvival E ν x (fun i => duration*weight i) /
        survival E ν (meanInverseTemperature weight x) duration ∧
    scheduleSurvival E ν x (fun i => duration*weight i) /
        survival E ν (meanInverseTemperature weight x) duration ≤
      Real.exp (-duration*((escapeRateCurvature E ν U/2)*inverseTemperatureVariance x weight)) := by
  rw [scheduleSurvival_div_constant]
  exact ⟨Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (hazardGap_upper E ν x weight L U hE hν hw hw1 hx) (neg_nonpos.mpr hd)),
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (hazardGap_lower E ν x weight L U hE hν hw hw1 hx) (neg_nonpos.mpr hd))⟩

/-- A zero-barrier model has exactly zero hazard premium and curvature. -/
lemma zero_barrier_gap_and_curvature (E ν : ι → ℝ) (x weight : η → ℝ)
    (hE : ∀ j, E j = 0) (hw1 : ∑ i, weight i = 1) (z : ℝ) :
    hazardGap E ν x weight = 0 ∧ escapeRateCurvature E ν z = 0 := by
  constructor
  · unfold hazardGap
    simp_rw [escapeRate_zero_barriers E ν hE]
    rw [← Finset.sum_mul, hw1, one_mul, sub_self]
  · simp [escapeRateCurvature,hE]

end ActivatedEscape
