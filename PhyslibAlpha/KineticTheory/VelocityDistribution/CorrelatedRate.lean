/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.KineticTheory.VelocityDistribution.BinaryReactionRate
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!

# Correlated binary encounters

Relative speed moments and reaction bounds for a joint velocity law.

## i. Overview

The incoming particles share a probability space. Their peculiar velocities X and Y
are measured relative to their respective means. The relative drift d is the difference
of those means. The root mean square peculiar speeds a and b have units of speed.
For a species of mass m, number density n and scalar pressure p, the corresponding
squared speed is 3p/(mn). The covariance below is a trace with units of squared speed.

The kernel takes squared relative speed as its argument. For binary reactions its value
at s is the cross section at √s times √s, in units of volume per time. Its expectation
is per pair. A volumetric rate also requires a pair density with units of inverse
volume squared.

## ii. Key results

* `relativeMoment_eq` separates drift, thermal motion and covariance.
* `relativeMoment_bounds` gives both endpoints using second moments alone.
* `endpoint_iff` characterizes equality by the alignment of the peculiar velocities.
* `correlatedRate_le` applies a two-speed test at the corrected mean.
* `rate_deficit` gives three contributions to the loss under a cross section ceiling.
* `attainable_iff` computes the full range for two fixed transverse marginals.

## iii. Table of contents

- A. The joint velocity law
- B. The covariance correction
- C. Sharp moment bounds
- D. Reaction kernels
- E. Two transverse streams

## iv. References

This calculation extends the moment comparison in
`PhyslibAlpha.KineticTheory.VelocityDistribution.BinaryReactionRate`.
-/

@[expose] public section

noncomputable section

namespace KineticTheory.CorrelatedRate

open MeasureTheory
open scoped RealInnerProductSpace

local notation "V" => EuclideanSpace ℝ (Fin 3)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-!

## A. The joint velocity law

-/

/-- A peculiar velocity with zero mean and prescribed mean square a².
Using a squared parameter allows both signs in the same residual identity. -/
structure Centered (μ : Measure Ω) (X : Ω → V) (a : ℝ) : Prop where
  integrable : Integrable X μ
  mean : ∫ w, X w ∂μ = 0
  finite : Integrable (fun w => ‖X w‖ ^ 2) μ
  moment : ∫ w, ‖X w‖ ^ 2 ∂μ = a ^ 2

/-- Trace of the cross covariance of the two centered velocities. -/
def covariance (μ : Measure Ω) (X Y : Ω → V) : ℝ := ∫ w, ⟪X w, Y w⟫ ∂μ

/-- Mean squared relative speed for a joint law with drift d. -/
def relativeMoment (μ : Measure Ω) (X Y : Ω → V) (d : V) : ℝ :=
  ∫ w, ‖d + (X w - Y w)‖ ^ 2 ∂μ

/-- Expected kernel per pair for two possibly dependent velocities. -/
def correlatedRate (μ : Measure Ω) (X Y : Ω → V) (d : V) (K : ℝ → ℝ) : ℝ :=
  ∫ w, K (‖d + (X w - Y w)‖ ^ 2) ∂μ

variable {X Y : Ω → V} {a b : ℝ}

/-!

## B. The covariance correction

-/

/-- The covariance exists under the two marginal second moment assumptions. -/
lemma integrable_inner (hx : Centered μ X a) (hy : Centered μ Y b) :
    Integrable (fun w => ⟪X w, Y w⟫) μ := by
  have hc : Continuous (fun p : V × V => ⟪p.1, p.2⟫) :=
    continuous_fst.inner continuous_snd
  refine (hx.finite.fun_add hy.finite).mono'
    (hc.comp_aestronglyMeasurable (hx.integrable.aestronglyMeasurable.prodMk
      hy.integrable.aestronglyMeasurable)) (ae_of_all _ fun w => ?_)
  apply (norm_inner_le_norm _ _).trans
  nlinarith [sq_nonneg (‖X w‖ - ‖Y w‖), sq_nonneg ‖X w‖, sq_nonneg ‖Y w‖]

private lemma integrable_difference (hx : Centered μ X a) (hy : Centered μ Y b) :
    Integrable (fun w => ‖X w - Y w‖ ^ 2) μ := by
  simp only [norm_sub_sq_real]
  exact (hx.finite.sub ((integrable_inner hx hy).const_mul 2)).add hy.finite

variable [IsProbabilityMeasure μ]

/-- The drift contributes a constant and a centered linear term. -/
lemma integrable_relative (hx : Centered μ X a) (hy : Centered μ Y b) (d : V) :
    Integrable (fun w => ‖d + (X w - Y w)‖ ^ 2) μ := by
  simp only [norm_add_sq_real]
  have h := (innerSL ℝ d).integrable_comp (hx.integrable.sub hy.integrable)
  exact ((integrable_const _).add (h.const_mul 2)).add (integrable_difference hx hy)

/-- Dependence changes the mean squared relative speed by minus twice the covariance. -/
lemma relativeMoment_eq (hx : Centered μ X a) (hy : Centered μ Y b) (d : V) :
    relativeMoment μ X Y d = ‖d‖ ^ 2 + a ^ 2 + b ^ 2 - 2 * covariance μ X Y := by
  have h : Integrable (fun w => ⟪d, X w - Y w⟫) μ :=
    (innerSL ℝ d).integrable_comp (hx.integrable.sub hy.integrable)
  have hz : ∫ w, ⟪d, X w - Y w⟫ ∂μ = 0 := by
    have e := (innerSL ℝ d).integral_comp_comm (hx.integrable.sub' hy.integrable)
    rw [integral_sub hx.integrable hy.integrable, hx.mean, hy.mean, sub_self, map_zero] at e
    exact e
  simp only [relativeMoment, norm_add_sq_real]
  rw [integral_add ((integrable_const _).fun_add (h.const_mul 2)) (integrable_difference hx hy),
    integral_add (integrable_const _) (h.const_mul 2), integral_const_mul, hz, integral_const,
    probReal_univ, one_smul]
  simp only [norm_sub_sq_real]
  rw [integral_add (hx.finite.sub' ((integrable_inner hx hy).const_mul 2)) hy.finite,
    integral_sub hx.finite ((integrable_inner hx hy).const_mul 2), integral_const_mul,
    hx.moment, hy.moment]
  unfold covariance
  ring

/-!

## C. Sharp moment bounds

-/

private lemma residual_eq (x y : V) (r s : ℝ) :
    ‖s • x + r • y‖ ^ 2 =
      s ^ 2 * ‖x‖ ^ 2 + 2 * s * r * ⟪x, y⟫ + r ^ 2 * ‖y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, inner_smul_right]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs]
  ring

omit [IsProbabilityMeasure μ] in
private lemma integrable_residual (hx : Centered μ X a) (hy : Centered μ Y b) :
    Integrable (fun w => ‖b • X w + a • Y w‖ ^ 2) μ := by
  simp only [residual_eq]
  exact ((hx.finite.const_mul _).add ((integrable_inner hx hy).const_mul _)).add
    (hy.finite.const_mul _)

/-- The gap to an endpoint measures the mean square alignment error. Negating
the second speed parameter switches from the upper endpoint to the lower one. -/
lemma residual (hx : Centered μ X a) (hy : Centered μ Y b) (d : V) :
    (∫ w, ‖b • X w + a • Y w‖ ^ 2 ∂μ) =
      a * b * (‖d‖ ^ 2 + (a + b) ^ 2 - relativeMoment μ X Y d) := by
  simp only [residual_eq]
  rw [integral_add ((hx.finite.const_mul _).fun_add ((integrable_inner hx hy).const_mul _))
      (hy.finite.const_mul _), integral_add (hx.finite.const_mul _)
      ((integrable_inner hx hy).const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, hx.moment, hy.moment, relativeMoment_eq hx hy]
  unfold covariance
  ring

omit [IsProbabilityMeasure μ] in
private lemma Centered.neg_param (hy : Centered μ Y b) : Centered μ Y (-b) :=
  { hy with moment := by rw [hy.moment, neg_sq] }

/-- The drift contribution is unchanged by the coupling. Only the thermal part varies. -/
lemma relativeMoment_bounds (hx : Centered μ X a) (hy : Centered μ Y b)
    (ha : 0 < a) (hb : 0 < b) (d : V) :
    ‖d‖ ^ 2 + (a - b) ^ 2 ≤ relativeMoment μ X Y d ∧
      relativeMoment μ X Y d ≤ ‖d‖ ^ 2 + (a + b) ^ 2 := by
  have h (s : ℝ) (hs : Centered μ Y s) :
      0 ≤ a * s * (‖d‖ ^ 2 + (a + s) ^ 2 - relativeMoment μ X Y d) := by
    rw [← residual hx hs]
    exact integral_nonneg fun w => sq_nonneg _
  constructor
  · have hl := h (-b) hy.neg_param
    rw [mul_neg, neg_mul, neg_nonneg, ← sub_eq_add_neg] at hl
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hl (mul_pos ha hb))
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (h b hy) (mul_pos ha hb))

/-- Equality at either signed endpoint is equivalent to an almost sure relation.
Parameters of the same sign describe opposite fluctuations. -/
lemma endpoint_iff (hx : Centered μ X a) (hy : Centered μ Y b)
    (ha : a ≠ 0) (hb : b ≠ 0) (d : V) :
    relativeMoment μ X Y d = ‖d‖ ^ 2 + (a + b) ^ 2 ↔
      ∀ᵐ w ∂μ, b • X w + a • Y w = 0 := by
  have h := integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (integrable_residual hx hy)
  rw [residual hx hy d, mul_eq_zero, or_iff_right (mul_ne_zero ha hb), sub_eq_zero,
    eq_comm] at h
  exact h.trans (Filter.eventually_congr (Filter.Eventually.of_forall fun w => by
    simp only [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero]))

/-!

## D. Reaction kernels

-/

/-- At the covariance-corrected mean M, testing pairs of squared speeds suffices
for a reaction ceiling even under dependent sampling. -/
lemma correlatedRate_le (hx : Centered μ X a) (hy : Centered μ Y b) (d : V)
    {K : ℝ → ℝ} (hK : Integrable (fun w => K (‖d + (X w - Y w)‖ ^ 2)) μ)
    {M c : ℝ} (hM : 0 < M) (hm : M = ‖d‖ ^ 2 + a ^ 2 + b ^ 2 - 2 * covariance μ X Y)
    (hc : K M ≤ c) (ht : ∀ s t, 0 ≤ s → s < M → M < t →
      (t - M) * (K s - c) + (M - s) * (K t - c) ≤ 0) :
    correlatedRate μ X Y d K ≤ c := by
  obtain ⟨r, hr⟩ := (VelocityDistribution.exists_affine_majorant_iff hM K).mpr ⟨hc, ht⟩
  have hi := (integrable_relative hx hy d).sub' (integrable_const M)
  have h := integral_mono hK ((integrable_const c).fun_add (hi.const_mul r))
    (fun w => hr _ (sq_nonneg _))
  rw [integral_add (integrable_const c) (hi.const_mul r), integral_const_mul,
    integral_sub (integrable_relative hx hy d) (integrable_const M), integral_const,
    integral_const, probReal_univ, one_smul, one_smul] at h
  have e : ∫ w, ‖d + (X w - Y w)‖ ^ 2 ∂μ = M := (relativeMoment_eq hx hy d).trans hm.symm
  unfold correlatedRate
  simpa only [e, sub_self, mul_zero, add_zero] using h

private lemma speed_error (hx : Centered μ X a) (hy : Centered μ Y b) (d : V) (R : ℝ) :
    (∫ w, (‖d + (X w - Y w)‖ - R) ^ 2 ∂μ) =
      relativeMoment μ X Y d - 2 * R * (∫ w, ‖d + (X w - Y w)‖ ∂μ) + R ^ 2 := by
  have hi := ((integrable_const d).fun_add (hx.integrable.sub' hy.integrable)).norm
  have e (s : ℝ) : (s - R) ^ 2 = s ^ 2 - 2 * R * s + R ^ 2 := by ring
  simp only [e]
  rw [integral_add ((integrable_relative hx hy d).sub' (hi.const_mul _)) (integrable_const _),
    integral_sub (integrable_relative hx hy d) (hi.const_mul _), integral_const_mul,
    integral_const, probReal_univ, one_smul]
  rfl

/-- Exact deficit in the speed-weighted cross section. The three terms track
unused cross section, variation in speed and imperfect opposite alignment. -/
lemma rate_deficit (hx : Centered μ X a) (hy : Centered μ Y b) (d : V)
    {A R : ℝ} (hR : R ^ 2 = ‖d‖ ^ 2 + (a + b) ^ 2)
    (σ : ℝ → ℝ)
    (hi : Integrable (fun w => σ ‖d + (X w - Y w)‖ * ‖d + (X w - Y w)‖) μ) :
    2 * R * (a * b) * (A * R - ∫ w, σ ‖d + (X w - Y w)‖ * ‖d + (X w - Y w)‖ ∂μ) =
      2 * R * (a * b) * (∫ w, (A - σ ‖d + (X w - Y w)‖) * ‖d + (X w - Y w)‖ ∂μ) +
      A * (a * b) * (∫ w, (‖d + (X w - Y w)‖ - R) ^ 2 ∂μ) +
      A * (∫ w, ‖b • X w + a • Y w‖ ^ 2 ∂μ) := by
  have hv := ((integrable_const d).fun_add (hx.integrable.sub' hy.integrable)).norm
  simp only [sub_mul]
  rw [integral_sub (hv.const_mul A) hi, integral_const_mul, speed_error hx hy,
    residual hx hy d, ← hR]
  ring

/-- Finite first moments suffice for a bounded nonnegative cross section. -/
lemma integrable_rate (hx : Integrable X μ) (hy : Integrable Y μ) (d : V)
    {A : ℝ} {σ : ℝ → ℝ} (hm : Measurable σ)
    (hσ : ∀ s, 0 ≤ s → 0 ≤ σ s ∧ σ s ≤ A) :
    Integrable (fun w => σ ‖d + (X w - Y w)‖ * ‖d + (X w - Y w)‖) μ := by
  have hv := ((integrable_const d).fun_add (hx.sub' hy)).norm
  have hs := hv.aestronglyMeasurable
  refine (hv.const_mul A).mono_nonneg
    ((hm.comp_aemeasurable hs.aemeasurable).aestronglyMeasurable.mul hs)
    (ae_of_all _ fun w => ?_) (ae_of_all _ fun w => ?_)
  · exact mul_nonneg (hσ _ (norm_nonneg _)).1 (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right (hσ _ (norm_nonneg _)).2 (norm_nonneg _)

/-- A uniform cross section bound controls the rate without knowing the coupling. -/
lemma rate_le (hx : Centered μ X a) (hy : Centered μ Y b) (ha : 0 < a) (hb : 0 < b)
    (d : V) {A R : ℝ} (hA : 0 ≤ A) (hr : 0 < R) (hR : R ^ 2 = ‖d‖ ^ 2 + (a + b) ^ 2)
    {σ : ℝ → ℝ} (hm : Measurable σ) (hσ : ∀ s, 0 ≤ s → 0 ≤ σ s ∧ σ s ≤ A) :
    (∫ w, σ ‖d + (X w - Y w)‖ * ‖d + (X w - Y w)‖ ∂μ) ≤ A * R := by
  have hi := integrable_rate hx.integrable hy.integrable d hm hσ
  have hp := mul_pos (mul_pos zero_lt_two hr) (mul_pos ha hb)
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ hp
  rw [rate_deficit hx hy d hR σ hi]
  refine add_nonneg (add_nonneg (mul_nonneg hp.le ?_) (mul_nonneg
    (mul_nonneg hA (mul_pos ha hb).le) ?_)) (mul_nonneg hA ?_)
  · exact integral_nonneg fun w =>
      mul_nonneg (sub_nonneg.mpr (hσ _ (norm_nonneg _)).2) (norm_nonneg _)
  · exact integral_nonneg fun w => sq_nonneg _
  · exact integral_nonneg fun w => sq_nonneg _

/-!

## E. Two transverse streams

The first coordinate carries drift and the second carries a symmetric pair of
opposing streams. Changing only the fraction of opposite signs keeps both marginal
laws fixed. For any kernel the attainable rates include the segment between its
values at the two extreme squared speeds.

-/

/-- Equal populations with opposite velocities. -/
def streams : Measure Bool :=
  ENNReal.ofReal (1 / 2) • (Measure.dirac true + Measure.dirac false)

/-- Fraction t of opposite stream pairs, with the remaining pairs moving together. -/
def pairing (t : ℝ) : Measure (Bool × Bool) :=
  ENNReal.ofReal (1 - t) • streams.map (fun i => (i, i)) +
  ENNReal.ofReal t • streams.map (fun i => (i, !i))

/-- Transverse peculiar velocity in a two-stream population. -/
def beam (r : ℝ) (i : Bool) : V :=
  if i then EuclideanSpace.single 1 r else -EuclideanSpace.single 1 r

lemma streams_probability : IsProbabilityMeasure streams := by
  constructor
  simp only [streams, smul_apply, smul_eq_mul, add_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _)]
  rw [mul_add, mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma weighted_sum (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    ENNReal.ofReal (1 - t) + ENNReal.ofReal t = 1 := by
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hu) ht, sub_add_cancel, ENNReal.ofReal_one]

lemma pairing_probability (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    IsProbabilityMeasure (pairing t) := by
  have := streams_probability
  constructor
  simp only [pairing, add_apply, smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_of_finite _) MeasurableSet.univ, Set.preimage_univ,
    measure_univ, mul_one]
  exact weighted_sum t ht hu

private lemma map_streams {E : Type*} [MeasurableSpace E] (F : Bool → E) :
    streams.map F =
      ENNReal.ofReal (1 / 2) • (Measure.dirac (F true) + Measure.dirac (F false)) := by
  have hm := measurable_of_finite F
  rw [streams, Measure.map_smul _ hm.aemeasurable, Measure.map_add _ _ hm,
    Measure.map_dirac, Measure.map_dirac]

/-- Both sign marginals are independent of the mixing fraction. -/
lemma marginals (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    (pairing t).map Prod.fst = streams ∧ (pairing t).map Prod.snd = streams := by
  have h : streams.map (!·) = streams := by
    rw [map_streams, add_comm]
    rfl
  have e : ENNReal.ofReal (1 - t) • streams + ENNReal.ofReal t • streams = streams := by
    rw [← add_smul, weighted_sum t ht hu, one_smul]
  constructor
  · rw [pairing, Measure.map_add _ _ measurable_fst,
      Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_map measurable_fst (measurable_of_finite _),
      Measure.map_map measurable_fst (measurable_of_finite _)]
    exact (show ENNReal.ofReal (1-t) • streams.map id + ENNReal.ofReal t • streams.map id =
      streams by rw [Measure.map_id]; exact e)
  · rw [pairing, Measure.map_add _ _ measurable_snd,
      Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_map measurable_snd (measurable_of_finite _),
      Measure.map_map measurable_snd (measurable_of_finite _)]
    exact (show ENNReal.ofReal (1-t) • streams.map id + ENNReal.ofReal t • streams.map (!·) =
      streams by rw [Measure.map_id, h]; exact e)

/-- Each symmetric transverse marginal has mean zero and mean squared speed r². -/
lemma beam_centered (ν : Measure (Bool × Bool)) [IsProbabilityMeasure ν]
    (j : Bool × Bool → Bool) (hj : ν.map j = streams) (r : ℝ) :
    Centered ν (fun p => beam r (j p)) r := by
  refine ⟨Integrable.of_finite, ?_, Integrable.of_finite, ?_⟩
  · rw [← integral_map_of_stronglyMeasurable (measurable_of_finite j)
      (measurable_of_finite (beam r)).stronglyMeasurable, hj, streams,
      integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
      (integrable_dirac (by simp)), integral_dirac, integral_dirac]
    simp [beam]
  · have e (i : Bool) : ‖beam r i‖ ^ 2 = r ^ 2 := by
      cases i <;> simp [beam, EuclideanSpace.single]
    simp only [e, integral_const, probReal_univ, one_smul]

private lemma transverse_sq (u a b : ℝ) (i j : Bool) :
    ‖(EuclideanSpace.single 0 u : V) + (beam a i - beam b j)‖ ^ 2 =
      if i = j then u ^ 2 + (a - b) ^ 2 else u ^ 2 + (a + b) ^ 2 := by
  cases i <;> cases j <;>
    simp [beam, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, EuclideanSpace.single,
      PiLp.single_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply] <;> ring

/-- Only the probability of opposite signs matters for transverse streams. -/
lemma transverse_rate (ν : Measure (Bool × Bool)) [IsProbabilityMeasure ν]
    (u a b : ℝ) (K : ℝ → ℝ) :
    correlatedRate ν (fun p => beam a p.1) (fun p => beam b p.2) (EuclideanSpace.single 0 u) K =
      (1 - ν.real {p | p.1 ≠ p.2}) * K (u ^ 2 + (a - b) ^ 2) +
        ν.real {p | p.1 ≠ p.2} * K (u ^ 2 + (a + b) ^ 2) := by
  let S : Set (Bool × Bool) := {p | p.1 ≠ p.2}
  let l := K (u ^ 2 + (a - b) ^ 2)
  let h := K (u ^ 2 + (a + b) ^ 2)
  have e : (fun p : Bool × Bool =>
      K (‖(EuclideanSpace.single 0 u : V) + (beam a p.1 - beam b p.2)‖ ^ 2)) =
      fun p => l + S.indicator (fun _ => h - l) p := by
    funext p
    rw [transverse_sq]
    by_cases hp : p.1 = p.2
    · simp [S, hp, l]
    · simp [S, hp, h, l]
  unfold correlatedRate
  rw [e, integral_add (integrable_const _) Integrable.of_finite, integral_const,
    probReal_univ, one_smul, integral_indicator_const _ (Set.toFinite S).measurableSet, smul_eq_mul]
  unfold l h S
  ring

private lemma pairing_opposite (t : ℝ) (ht : 0 ≤ t) :
    (pairing t).real {p | p.1 ≠ p.2} = t := by
  have := streams_probability
  let S : Set (Bool × Bool) := {p | p.1 ≠ p.2}
  have he : (fun i : Bool => (i, i)) ⁻¹' S = ∅ := by ext; simp [S]
  have hu : (fun i : Bool => (i, !i)) ⁻¹' S = Set.univ := by
    ext i
    cases i <;> simp [S]
  have hs := (Set.toFinite S).measurableSet
  unfold Measure.real pairing
  rw [add_apply, smul_apply, smul_apply, Measure.map_apply (measurable_of_finite _) hs,
    Measure.map_apply (measurable_of_finite _) hs, he, hu, measure_empty, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_zero, zero_add, mul_one, ENNReal.toReal_ofReal ht]

/-- Exact attainable set for a fixed pair of symmetric two-stream marginals.
The interpolation weight is the probability of opposite transverse velocities. -/
lemma attainable_iff (u a b : ℝ) (K : ℝ → ℝ) (c : ℝ) :
    (∃ ν : Measure (Bool × Bool), IsProbabilityMeasure ν ∧
      ν.map Prod.fst = streams ∧ ν.map Prod.snd = streams ∧
      correlatedRate ν (fun p => beam a p.1) (fun p => beam b p.2)
        (EuclideanSpace.single 0 u) K = c) ↔
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      (1 - t) * K (u ^ 2 + (a - b) ^ 2) + t * K (u ^ 2 + (a + b) ^ 2) = c := by
  constructor
  · rintro ⟨ν, hν, _, _, rfl⟩
    exact ⟨ν.real {p | p.1 ≠ p.2}, measureReal_nonneg, measureReal_le_one,
      (transverse_rate ν u a b K).symm⟩
  · rintro ⟨t, ht, hu, rfl⟩
    have hp := pairing_probability t ht hu
    have hm := marginals t ht hu
    refine ⟨pairing t, hp, hm.1, hm.2, ?_⟩
    rw [transverse_rate, pairing_opposite t ht]

/-- A constant cross section attains the uniform rate bound. The two velocities
have arbitrary prescribed thermal speeds and a transverse drift of magnitude |u|. -/
lemma rate_attained (u a b A : ℝ) :
    ∃ ν : Measure (Bool × Bool), IsProbabilityMeasure ν ∧
      ν.map Prod.fst = streams ∧ ν.map Prod.snd = streams ∧
      Centered ν (fun p => beam a p.1) a ∧ Centered ν (fun p => beam b p.2) b ∧
      (∫ p, A * ‖(EuclideanSpace.single 0 u : V) + (beam a p.1 - beam b p.2)‖ ∂ν) =
        A * √(u ^ 2 + (a + b) ^ 2) := by
  have h := (attainable_iff u a b (fun s => A * √s) (A * √(u ^ 2 + (a + b) ^ 2))).mpr
    ⟨1, zero_le_one, le_rfl, by simp⟩
  obtain ⟨ν, hν, hf, hg, hr⟩ := h
  refine ⟨ν, hν, hf, hg, beam_centered ν _ hf a, beam_centered ν _ hg b, ?_⟩
  simpa only [correlatedRate, Real.sqrt_sq (norm_nonneg _)] using hr

end KineticTheory.CorrelatedRate
