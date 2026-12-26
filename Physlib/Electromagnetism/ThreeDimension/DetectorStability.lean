/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Integral
public import Physlib.SpaceAndTime.Space.Integrals.Basic

/-!
# Stability of spatial measurements

Quantitative estimates for detector displacement, energy and baseline geometry.

## i. Overview

A fixed time slice absorbs temporal phase into the phase offsets. The spatial
angular wavenumber bound therefore works uniformly in time. Energy is measured
using Euclidean volume on physical space. For unwrapped delay measurements the
squared gain is the energy of the vector of baseline projections.

## ii. Key results

- `harmonic_displacement` controls a finite spectrum by its amplitude budget.
- `detection_margin` combines displacement and additive noise.
- `baseline_gain_bound` and `orthogonal_gain` give a sharp design bound.
- `finite_energy_ridges` rules out finite energy for nonzero finite plane sums.
- `covered_energy` bounds localized energy from spatial samples.

## iii. Table of contents

- A. Displacement and noise
- B. Baseline geometry
- C. Finite energy and plane profiles
- D. A spatial cover for localized fields

## iv. References

* None.
-/

@[expose] public noncomputable section

namespace Electromagnetism.ThreeDimension

open Space InnerProductSpace MeasureTheory

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-!
## A. Displacement and noise
-/

variable {ι : Type} [Fintype ι]

/-- One real vector channel of a harmonic superposition at a fixed time. -/
def harmonicRecord (s : ι → Direction) (k phase : ι → ℝ) (a : ι → V) (x : Space) : V :=
  ∑ i, Real.cos (k i * ⟪x, (s i).unit⟫_ℝ + phase i) • a i

/-- The displacement error is at most the spatial angular wavenumber cutoff
times the sum of amplitude norms times the placement error. -/
lemma harmonic_displacement (s : ι → Direction) (k phase : ι → ℝ) (a : ι → V)
    {K : ℝ} (hk : ∀ i, |k i| ≤ K) (x y : Space) :
    ‖harmonicRecord s k phase a x - harmonicRecord s k phase a y‖ ≤
      K * (∑ i, ‖a i‖) * ‖x - y‖ := by
  unfold harmonicRecord
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right (Real.abs_cos_sub_cos_le _ _) (norm_nonneg _)).trans ?_
  rw [add_sub_add_right_eq_sub, ← mul_sub, ← inner_sub_left, abs_mul, mul_right_comm K]
  have h := abs_real_inner_le_norm (x - y) (s i).unit
  rw [(s i).norm, mul_one] at h
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hk i) h (abs_nonneg _)
    ((abs_nonneg _).trans (hk i))) (norm_nonneg _)

/-- A strict margin guarantees detection above threshold even with
adversarial placement error and additive vector noise. -/
lemma detection_margin {f : Space → V} {x y : Space} {m : V} {L δ ε τ : ℝ}
    (hl : 0 ≤ L) (hf : ‖f x - f y‖ ≤ L * ‖x - y‖)
    (hp : ‖x - y‖ ≤ δ) (hn : ‖f y - m‖ ≤ ε)
    (h : τ + L * δ + ε < ‖f x‖) : τ < ‖m‖ := by
  linarith [norm_sub_norm_le (f x) (f y), norm_sub_norm_le (f y) m,
    mul_le_mul_of_nonneg_left hp hl]

/-!
## B. Baseline geometry
-/

/-- Squared Euclidean separation of unwrapped projection data for a
difference vector of slownesses or wave vectors. -/
def baselineGain (b : ι → Space) (v : Space) : ℝ := ∑ i, ⟪v, b i⟫_ℝ ^ 2

/-- Every uniform lower gain costs at least three times that gain in
squared baseline length. This holds for any number of baselines. -/
lemma baseline_gain_bound (b : ι → Space) {g : ℝ}
    (hg : ∀ v : Space, g * ‖v‖ ^ 2 ≤ baselineGain b v) :
    3 * g ≤ ∑ i, ‖b i‖ ^ 2 := by
  have h (j : Fin 3) : g ≤ ∑ i, (b i j) ^ 2 := by
    have e (i : ι) : ⟪Space.basis j, b i⟫_ℝ = b i j := by
      rw [real_inner_comm, Space.inner_basis]
    simpa only [baselineGain, Space.basis.orthonormal.1 j, one_pow, mul_one, e]
      using hg (Space.basis j)
  simp_rw [Space.norm_sq_eq]
  rw [Finset.sum_comm]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)

/-- Three perpendicular baselines of equal length attain the gain bound
in every direction, including the worst one. -/
lemma orthogonal_gain (r : ℝ) (v : Space) :
    baselineGain (fun j : Fin 3 => r • Space.basis j) v = r ^ 2 * ‖v‖ ^ 2 ∧
    (∑ j : Fin 3, ‖r • (Space.basis j : Space)‖ ^ 2) = 3 * r ^ 2 := by
  constructor
  · simp [baselineGain, real_inner_smul_right, Space.inner_basis, mul_pow,
      Space.norm_sq_eq, Finset.mul_sum]
  · simp [norm_smul, Space.basis.orthonormal.1]

/-- A lower amplitude gain r falls by at most the root sum of squared
baseline displacements. In particular a displacement budget δ < r preserves
injectivity of the unwrapped measurement map. -/
lemma perturbed_gain (b c : ι → Space) {r δ : ℝ} (hd : 0 ≤ δ) (hr : δ ≤ r)
    (hg : ∀ v : Space, r ^ 2 * ‖v‖ ^ 2 ≤ baselineGain b v)
    (he : ∑ i, ‖b i - c i‖ ^ 2 ≤ δ ^ 2) (v : Space) :
    (r - δ) ^ 2 * ‖v‖ ^ 2 ≤ baselineGain c v := by
  let a (d : ι → Space) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => ⟪v, d i⟫_ℝ
  have eq (d) : baselineGain d v = ‖a d‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hs : ‖a b - a c‖ ^ 2 ≤ (δ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he (sq_nonneg ‖v‖))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    change (⟪v, b i⟫_ℝ - ⟪v, c i⟫_ℝ) ^ 2 ≤ _
    rw [← inner_sub_right, ← mul_pow, mul_comm, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have hb := hg v
  rw [eq, ← mul_pow] at hb
  have h₁ : r * ‖v‖ ≤ ‖a b‖ := le_of_sq_le_sq hb (norm_nonneg _)
  have h₂ : ‖a b - a c‖ ≤ δ * ‖v‖ := le_of_sq_le_sq hs (by positivity)
  rw [eq, ← mul_pow]
  apply pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hr) (norm_nonneg _))
  linarith [norm_sub_norm_le (a b) (a c)]

/-- Two candidates fitting the same unwrapped readings within squared
error budget η have squared parameter distance at most 4η divided by gain. -/
lemma baseline_noise (b : ι → Space) (m : ι → ℝ) (x y : Space) {g η : ℝ}
    (hg : ∀ v : Space, g * ‖v‖ ^ 2 ≤ baselineGain b v)
    (hx : ∑ i, (⟪x, b i⟫_ℝ - m i) ^ 2 ≤ η)
    (hy : ∑ i, (⟪y, b i⟫_ℝ - m i) ^ 2 ≤ η) :
    g * ‖x - y‖ ^ 2 ≤ 4 * η := by
  refine (hg _).trans ?_
  calc
    _ ≤ ∑ i, (2 * (⟪x, b i⟫_ℝ - m i) ^ 2 + 2 * (⟪y, b i⟫_ℝ - m i) ^ 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [inner_sub_left]
      nlinarith [sq_nonneg (⟪x, b i⟫_ℝ + ⟪y, b i⟫_ℝ - 2 * m i)]
    _ ≤ _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; linarith

/-!
## C. Finite energy and plane profiles
-/

private lemma periodic_zero (f : Space → V) (hc : Continuous f) (he : MemLp f 2 volume)
    (u : Space) (hu : ‖u‖ = 1) (hp : Function.Periodic f u) (x : Space) : f x = 0 := by
  let g (y : Space) := ‖f y‖ ^ 2 * Real.arctan ⟪y, u⟫_ℝ
  have gc : Continuous g := by unfold g; fun_prop
  have gi : Integrable g := by
    refine ((memLp_two_iff_integrable_sq_norm he.aestronglyMeasurable).mp he).mul_bdd
      (c := Real.pi / 2) (by fun_prop) (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩).le
  have gt : Integrable (fun y => g (y + u)) :=
    ((measurePreserving_add_right volume u).integrable_comp gi.aestronglyMeasurable).mpr gi
  have inc (y : Space) : Real.arctan ⟪y, u⟫_ℝ < Real.arctan ⟪y + u, u⟫_ℝ := by
    rw [inner_add_left, real_inner_self_eq_norm_sq, hu]
    exact Real.arctan_strictMono (by norm_num)
  by_contra hx
  have pos : 0 < ∫ y, g (y + u) - g y := by
    refine integral_pos_of_integrable_nonneg_ne_zero (x := x)
      ((gc.comp (continuous_id.add continuous_const)).sub gc) (gt.sub gi) ?_ ?_
    · intro y
      change 0 ≤ g (y + u) - g y
      unfold g
      rw [hp y]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (inc y).le (sq_nonneg _))
    · unfold g
      rw [hp x]
      exact (sub_pos.mpr (mul_lt_mul_of_pos_left (inc x)
        (pow_pos (norm_pos_iff.mpr hx) 2))).ne'
  rw [integral_sub gt gi, integral_add_right_eq_self, sub_self] at pos
  exact lt_irrefl _ pos

omit [Fintype ι] in
private lemma periodic_sum_zero (S : Finset ι) (f : ι → Space → V)
    (hc : ∀ i, Continuous (f i)) (hp : ∀ i, ∃ u, ‖u‖ = 1 ∧ Function.Periodic (f i) u)
    (he : MemLp (fun x => ∑ i ∈ S, f i x) 2 volume) (x : Space) :
    ∑ i ∈ S, f i x = 0 := by
  classical
  induction S using Finset.induction_on generalizing f x with
  | empty => simp
  | @insert i S hi ih =>
    obtain ⟨u, hu, h⟩ := hp i
    let g (y : Space) := ∑ j ∈ insert i S, f j y
    refine periodic_zero g (continuous_finsetSum _ fun j _ => hc j) he u hu ?_ x
    let d (j : ι) (y : Space) := f j (y + u) - f j y
    have eq (y : Space) : g (y + u) - g y = ∑ j ∈ S, d j y := by
      simp only [g, d, Finset.sum_insert hi, h y, add_sub_add_left_eq_sub,
        Finset.sum_sub_distrib]
    have de : MemLp (fun y => ∑ j ∈ S, d j y) 2 volume := by
      rw [← funext eq]
      exact (he.comp_measurePreserving (measurePreserving_add_right volume u)).sub he
    intro y
    rw [← sub_eq_zero, eq]
    refine ih d (fun j => by unfold d; fun_prop) ?_ de y
    intro j
    obtain ⟨v, hv, hj⟩ := hp j
    refine ⟨v, hv, fun z => ?_⟩
    unfold d
    rw [add_right_comm z v u, hj, hj]

/-- At a fixed time, a finite sum of continuous plane profiles with finite
whole-space squared norm vanishes. Only the total field must be in L². -/
lemma finite_energy_ridges (s : ι → Direction) (f : ι → ℝ → V)
    (hc : ∀ i, Continuous (f i))
    (he : MemLp (fun x : Space => ∑ i, f i ⟪x, (s i).unit⟫_ℝ) 2 volume) (x : Space) :
    ∑ i, f i ⟪x, (s i).unit⟫_ℝ = 0 := by
  refine periodic_sum_zero Finset.univ (fun i y => f i ⟪y, (s i).unit⟫_ℝ)
    (fun i => (hc i).comp (continuous_id.inner continuous_const)) ?_ he x
  intro i
  have h : Submodule.span ℝ ({(s i).unit} : Set Space) ≠ ⊤ := by
    apply ne_of_lt
    apply span_lt_top_of_card_lt_finrank
    simp [Space.finrank_eq_dim]
  obtain ⟨u, hu, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.orthogonal_eq_bot_iff.mp h)
  have hz := (Submodule.mem_orthogonal _ _).mp hu (s i).unit (Submodule.subset_span (by simp))
  refine ⟨‖u‖⁻¹ • u, norm_smul_inv_norm hn, fun y => ?_⟩
  rw [real_inner_comm] at hz
  dsimp only
  rw [inner_add_left, real_inner_smul_left, hz, mul_zero, add_zero]

/-!
## D. A spatial cover for localized fields
-/

/-- An array covering a finite observation region controls its field energy.
The sample bound ε may include both a detection threshold and sensor noise. -/
lemma covered_energy (f : Space → V) (he : MemLp f 2 volume)
    (D U : Set Space) (hu : MeasurableSet U) (hv : volume U ≠ ⊤)
    {L ρ ε : ℝ} (hl : 0 ≤ L)
    (hf : ∀ x ∈ U, ∀ y ∈ D, ‖f x - f y‖ ≤ L * ‖x - y‖)
    (hc : ∀ x ∈ U, ∃ y ∈ D, ‖x - y‖ ≤ ρ) (hd : ∀ y ∈ D, ‖f y‖ ≤ ε) :
    (∫ x in U, ‖f x‖ ^ 2) ≤ volume.real U * (ε + L * ρ) ^ 2 := by
  have hi := (memLp_two_iff_integrable_sq_norm he.aestronglyMeasurable).mp he
  rw [← smul_eq_mul, ← setIntegral_const]
  refine setIntegral_mono_on hi.integrableOn (integrableOn_const hv) hu fun x hx => ?_
  obtain ⟨y, hy, hxy⟩ := hc x hx
  apply pow_le_pow_left₀ (norm_nonneg _)
  linarith [norm_sub_norm_le (f x) (f y), hf x hx y hy, hd y hy,
    mul_le_mul_of_nonneg_left hxy hl]

end Electromagnetism.ThreeDimension
