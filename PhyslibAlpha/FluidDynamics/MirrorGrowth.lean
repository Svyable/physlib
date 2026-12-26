/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!

# Growing drift kinetic mirror modes

A positive real growth rate exists precisely above the kinetic mirror threshold.

## i. Overview

Take cold electrons, unit parallel wave number and long wavelength perpendicular
pressure balance without field line tension. The magnetic perturbation is
`exp (g t) cos z`. Divide the perturbed ion distribution by the equilibrium
distribution times the magnetic moment over parallel temperature. With a Maxwellian
parallel derivative the linear drift kinetic equation becomes
`∂t h + v ∂z h = v exp (g t) sin z`.

Pair opposite velocities before averaging. The pressure closure uses the second moment
of the exponential perpendicular energy weight. The dispersion argument works for any
probability law on paired velocities without mass at zero, including Gaussian sampling.
This is a reduced linear model. It does not derive the ordering from Vlasov-Maxwell.

## ii. Key results

- `FluidDynamics.MirrorGrowth.vlasov` verifies the linear drift kinetic equation.
- `FluidDynamics.MirrorGrowth.growing_iff` gives existence and uniqueness of the rate.

## iii. Table of contents

- A. Streaming solution
- B. Integrated dispersion relation

## iv. References

* E. A. Kuznetsov, T. Passot and P. L. Sulem, Dynamical model for nonlinear mirror modes
  near threshold, for the kinetic setting. [ref: kuznetsov_mirror_2007]
-/

@[expose] public noncomputable section

namespace FluidDynamics.MirrorGrowth

open MeasureTheory Set Filter
open scoped Topology

/-!

## A. Streaming solution

-/

/-- In phase response with the pressure reducing sign removed. -/
def weight (g v : ℝ) : ℝ := v ^ 2 / (g ^ 2 + v ^ 2)

/-- Real Fourier mode of the normalized distribution perturbation. -/
def mode (g v t z : ℝ) : ℝ :=
  Real.exp (g * t) * (g * v / (g ^ 2 + v ^ 2) * Real.sin z - weight g v * Real.cos z)

/-- The odd streaming contribution drops out of the pressure moment. -/
lemma paired (g v t z : ℝ) : (mode g v t z + mode g (-v) t z) / 2 =
    -weight g v * Real.exp (g * t) * Real.cos z := by
  simp only [mode, weight, neg_sq]
  ring

/-- Both classical partial derivatives exist and solve the forced transport equation. -/
lemma streaming {g : ℝ} (hg : 0 < g) (v t z : ℝ) :
    ∃ a b, HasDerivAt (fun s => mode g v s z) a t ∧ HasDerivAt (mode g v t) b z ∧
      a + v * b = v * Real.exp (g * t) * Real.sin z := by
  refine ⟨_, _, (((hasDerivAt_id' t).const_mul g).exp.mul_const _),
    (((Real.hasDerivAt_sin z).const_mul (g * v / (g ^ 2 + v ^ 2))).sub
      ((Real.hasDerivAt_cos z).const_mul (weight g v))).const_mul (Real.exp (g * t)), ?_⟩
  unfold weight
  have hd : 0 < g ^ 2 + v ^ 2 := by positivity
  field_simp
  ring

/-- Equilibrium Maxwellian along the field. The amplitude can depend on moment. -/
def background (A Q v : ℝ) : ℝ := A * Real.exp (-(v ^ 2) / (2 * Q))

/-- Magnetic perturbation in units of the equilibrium field. -/
def field (g t z : ℝ) : ℝ := Real.exp (g * t) * Real.cos z

/-- Distribution perturbation at fixed magnetic moment m. -/
def perturbation (A Q m g v t z : ℝ) : ℝ := m / Q * background A Q v * mode g v t z

/-- The unscaled linear drift kinetic Vlasov equation. Differentiating the
equilibrium in velocity and the magnetic wave in space produces the mirror force. -/
lemma vlasov {g Q : ℝ} (hg : 0 < g) (hq : 0 < Q) (A m v t z : ℝ) :
    deriv (fun s => perturbation A Q m g v s z) t +
      v * deriv (perturbation A Q m g v t) z -
      m * deriv (field g t) z * deriv (background A Q) v = 0 := by
  obtain ⟨a, b, ha, hb, he⟩ := streaming hg v t z
  have h₁ : HasDerivAt (background A Q) (-(v / Q) * background A Q v) v := by
    refine (((((hasDerivAt_id' v).mul (hasDerivAt_id' v)).neg.div_const
      (2 * Q)).exp.const_mul A).congr_deriv ?_).congr_of_eventuallyEq ?_
    · unfold background
      simp only [Pi.neg_apply, Pi.mul_apply, sq]
      field_simp
      ring
    · filter_upwards with x
      simp [background, sq]
  have h₂ : HasDerivAt (field g t) (Real.exp (g * t) * -Real.sin z) z :=
    (Real.hasDerivAt_cos z).const_mul _
  unfold perturbation
  rw [(ha.const_mul _).deriv, (hb.const_mul _).deriv, h₂.deriv, h₁.deriv]
  linear_combination (m / Q * background A Q v) * he

/-!

## B. Integrated dispersion relation

-/

/-- The perpendicular energy moment entering the linearized pressure. -/
lemma moment : (∫ x : ℝ in Ioi 0, Real.exp (-x) * x ^ 2) = 2 := by
  have h := Real.Gamma_eq_integral (show (0 : ℝ) < 3 by norm_num)
  norm_num at h
  exact h.symm

variable (μ : Measure ℝ)

/-- Velocity average of the paired response. -/
def response (g : ℝ) : ℝ := ∫ v, weight g v ∂μ

/-- The actual paired distribution moment cancels the geometric and magnetic pressures
at every time and parallel position precisely at a root of the dispersion equation. -/
lemma balance_iff (P Q M g : ℝ) :
    (∀ t z, Q * (M + 2 * P) * (Real.exp (g * t) * Real.cos z) +
      P ^ 2 * (∫ x : ℝ in Ioi 0, Real.exp (-x) * x ^ 2) *
        (∫ v, (mode g v t z + mode g (-v) t z) / 2 ∂μ) = 0) ↔
      2 * P ^ 2 * response μ g = Q * (M + 2 * P) := by
  simp only [paired, moment, integral_mul_const, integral_neg, response]
  constructor
  · intro h
    have hz := h 0 0
    simp only [mul_zero, Real.exp_zero, Real.cos_zero, mul_one] at hz
    linarith
  · intro h t z
    rw [← h]
    ring

private lemma meas (g : ℝ) : AEStronglyMeasurable (weight g) μ := by
  unfold weight
  exact (show Measurable (fun v : ℝ => v ^ 2 / (g ^ 2 + v ^ 2)) by
    fun_prop).aestronglyMeasurable

private lemma bound (g : ℝ) : ∀ᵐ v ∂μ, ‖weight g v‖ ≤ 1 := by
  filter_upwards with v
  unfold weight
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ (by nlinarith) (by positivity)

variable [IsProbabilityMeasure μ]

/-- The resonant denominator poses no obstruction to continuity at zero growth. -/
lemma continuous_response (hμ : ∀ᵐ v ∂μ, v ≠ 0) : Continuous (response μ) := by
  apply continuous_of_dominated (meas μ) (bound μ) (integrable_const _)
  filter_upwards [hμ] with v hv
  exact continuous_const.div (by fun_prop) (fun g => by positivity)

/-- Faster growth strictly reduces the pressure response. -/
lemma decreasing (hμ : ∀ᵐ v ∂μ, v ≠ 0) : StrictAntiOn (response μ) (Ici 0) := by
  intro a ha b _ hab
  have hi (g : ℝ) : Integrable (weight g) μ :=
    Integrable.mono' (integrable_const _) (meas μ g) (bound μ g)
  have hp : ∀ᵐ v ∂μ, 0 < (weight a - weight b) v := by
    filter_upwards [hμ] with v hv
    rw [Pi.sub_apply, sub_pos]
    exact div_lt_div_of_pos_left (sq_pos_of_ne_zero hv) (by positivity)
      (add_lt_add_left (pow_lt_pow_left₀ hab (mem_Ici.mp ha) (by decide : 2 ≠ 0)) _)
  unfold response
  rw [← sub_pos, ← integral_sub (hi a) (hi b)]
  apply (integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ h => h.le) ((hi a).sub (hi b))).2
  have he : Function.support (weight a - weight b) =ᵐ[μ] univ := by
    filter_upwards [hp] with v hv
    exact iff_of_true hv.ne' (mem_univ v)
  rw [measure_congr he, measure_univ]
  exact zero_lt_one

/-- Large rates suppress the entire kinetic response, even for unbounded velocities. -/
lemma decay : Tendsto (fun n : ℕ => response μ n) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => (1 : ℝ))
    (fun n => meas μ n) (integrable_const _) (fun n => bound μ n)
    (f := fun _ => 0) (by
      filter_upwards with v
      exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)))
  simpa only [response, integral_zero] using h

/-- For perpendicular and parallel pressures P and Q and twice magnetic pressure M,
the pressure balance admits exactly one growing rate iff the static slope is negative. -/
lemma growing_iff (hμ : ∀ᵐ v ∂μ, v ≠ 0) {P Q M : ℝ} (hp : 0 < P) (hq : 0 < Q)
    (hm : 0 ≤ M) :
    (∃! g : ℝ, 0 < g ∧ 2 * P ^ 2 * response μ g = Q * (M + 2 * P)) ↔
      Q * (M + 2 * P) < 2 * P ^ 2 := by
  have hz : response μ 0 = 1 := by
    have e : weight 0 =ᵐ[μ] fun _ => 1 := by
      filter_upwards [hμ] with v hv
      simp [weight, hv]
    rw [response, integral_congr_ae e]
    simp
  let F (g : ℝ) := 2 * P ^ 2 * response μ g
  have hf : StrictAntiOn F (Ici 0) := fun _ ha _ hb h =>
    mul_lt_mul_of_pos_left (decreasing μ hμ ha hb h) (by positivity)
  have h0 : F 0 = 2 * P ^ 2 := by simp [F, hz]
  constructor
  · rintro ⟨g, ⟨hg, he⟩, _⟩
    rw [← he]
    change F g < _
    rw [← h0]
    exact hf le_rfl hg.le hg
  intro h
  have ht : Tendsto (fun n : ℕ => F n) atTop (𝓝 0) := by
    simpa [F] using (decay μ).const_mul (2 * P ^ 2)
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds
    (show 0 < Q * (M + 2 * P) by positivity))).exists
  obtain ⟨g, hg, he⟩ := intermediate_value_Ioo' (Nat.cast_nonneg n)
    (show Continuous F from continuous_const.mul (continuous_response μ hμ)).continuousOn
    (show Q * (M + 2 * P) ∈ Ioo (F n) (F 0) from ⟨hn, h0.symm ▸ h⟩)
  exact ⟨g, ⟨hg.1, he⟩, fun _ hy => hf.injOn hy.1.le hg.1.le (hy.2.trans he.symm)⟩

/-- Existence of a growing wave satisfying pressure balance for all positions and times.
The distribution associated to each such wave satisfies the kinetic equation by
`FluidDynamics.MirrorGrowth.vlasov`. -/
lemma wave_iff (hμ : ∀ᵐ v ∂μ, v ≠ 0) {P Q M : ℝ} (hp : 0 < P) (hq : 0 < Q)
    (hm : 0 ≤ M) :
    (∃! g : ℝ, 0 < g ∧ ∀ t z, Q * (M + 2 * P) * field g t z +
      P ^ 2 * (∫ x : ℝ in Ioi 0, Real.exp (-x) * x ^ 2) *
        (∫ v, (mode g v t z + mode g (-v) t z) / 2 ∂μ) = 0) ↔
      Q * (M + 2 * P) < 2 * P ^ 2 := by
  simp only [field, balance_iff]
  exact growing_iff μ hμ hp hq hm

end FluidDynamics.MirrorGrowth
