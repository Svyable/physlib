/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.QuantumMechanics.MovingCavity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Ultraviolet convergence for smooth reflected phases

A nonstationary phase estimate gives finite total outgoing radiation.

## i. Overview

On the normalized output interval, the intermediate estimate assumes that the phase
admits a three times continuously differentiable extension with positive derivative and
matching first and second derivatives at the ends. The phase itself advances by two.
A single compact parameter covers every ratio of the two positive mode indices.

## ii. Key results

- `oscillation_bound` bounds the integral before mode normalization.
- `smooth_mirror` proves summability directly from a C³ null reflection with positive slope.

## iii. Table of contents

- A. Smooth phase estimates
- B. Mode energies

## iv. References

- None.
-/

@[expose] public section

namespace QuantumMechanics.DynamicalCasimir.MirrorUltraviolet
open Real Constants Mirror intervalIntegral
noncomputable section

/-!
## A. Smooth phase estimates
-/

/-- Smooth orientation-preserving lift over the output period. -/
structure Lift where
  /-- Phase. -/
  F : ℝ → ℝ
  /-- First derivative. -/
  p : ℝ → ℝ
  /-- Second derivative. -/
  q : ℝ → ℝ
  /-- Third derivative. -/
  r : ℝ → ℝ
  /-- Derivative of the phase. -/
  dF : ∀ x, HasDerivAt F (p x) x
  /-- Derivative of the slope. -/
  dp : ∀ x, HasDerivAt p (q x) x
  /-- Derivative of the curvature. -/
  dq : ∀ x, HasDerivAt q (r x) x
  /-- Continuous third derivative. -/
  cr : Continuous r
  /-- Orientation. -/
  pos : ∀ x, 0 < p x
  /-- One full traversal. -/
  period : F 2 = F 0 + 2
  /-- Slope matches. -/
  slope : p 2 = p 0
  /-- Curvature matches. -/
  curve : q 2 = q 0

variable (P : Lift)

/-- Normalized instantaneous phase speed for relative input frequency `t`. -/
def speed (t x : ℝ) := 1 - t + t * P.p x

lemma speed_pos {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) : 0 < speed P t x := by
  unfold speed
  rcases ht.1.eq_or_lt with h | h
  · rw [← h]; norm_num
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos h (P.pos x))

/-- Correction cancelling the first derivative of the reciprocal speed. -/
def correction (t x : ℝ) := t * P.q x / speed P t x ^ 3

/-- Derivative of the correction. -/
def remainder (t x : ℝ) :=
  (t * P.r x * speed P t x ^ 3 - t * P.q x *
    (3 * speed P t x ^ 2 * (t * P.q x))) / (speed P t x ^ 3) ^ 2

lemma correction_deriv {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    HasDerivAt (correction P t) (remainder P t x) x := by
  have hd := ((P.dp x).const_mul t).const_add (1 - t)
  exact ((P.dq x).const_mul t).fun_div (hd.pow 3) (pow_ne_zero _ (speed_pos P ht x).ne')

lemma uniform_bound : ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    ∀ x ∈ Set.uIcc (0 : ℝ) 2, ‖remainder P t x‖ ≤ C := by
  have cp := continuous_iff_continuousAt.mpr fun x ↦ (P.dp x).continuousAt
  have cq := continuous_iff_continuousAt.mpr fun x ↦ (P.dq x).continuousAt
  have cr := P.cr
  have hc : ContinuousOn (fun z : ℝ × ℝ => remainder P z.1 z.2)
      (Set.Icc 0 1 ×ˢ Set.uIcc 0 2) := by
    unfold remainder
    refine ContinuousOn.div ?_ ?_ (fun z hz ↦ pow_ne_zero _ (pow_ne_zero _
      (speed_pos P hz.1 z.2).ne'))
    all_goals unfold speed; fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn hc
  exact ⟨C, fun t ht x hx ↦ hC (t, x) ⟨ht, hx⟩⟩

/-- Twice integrating by parts as a single product derivative. -/
lemma primitive {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (s : ℂ) (g : ℝ → ℂ)
    (hg : ∀ x, HasDerivAt g (s * speed P t x * g x) x) (x : ℝ) :
    HasDerivAt (fun y => (s * ((speed P t y)⁻¹ : ℝ) + correction P t y) * g y)
      (s ^ 2 * g x + (remainder P t x : ℂ) * g x) x := by
  have hd : HasDerivAt (speed P t) (t * P.q x) x :=
    ((P.dp x).const_mul t).const_add (1 - t)
  have hn := (speed_pos P ht x).ne'
  have h := (((hd.fun_inv hn).ofReal_comp.const_mul s).add
    (correction_deriv P ht x).ofReal_comp).fun_mul (hg x)
  convert h using 1
  · simp only [Pi.add_apply, correction]
    push_cast
    have hn' : (speed P t x : ℂ) ≠ 0 := by exact_mod_cast hn
    field_simp
    ring

lemma oscillation_bound : ∃ B : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (s : ℂ) (g : ℝ → ℂ),
    (∀ x, HasDerivAt g (s * speed P t x * g x) x) → g 2 = g 0 → (∀ x, ‖g x‖ = 1) →
    ‖s‖ ^ 2 * ‖∫ x in (0 : ℝ)..2, g x‖ ≤ B := by
  obtain ⟨C, hC⟩ := uniform_bound P
  refine ⟨C * |(2 : ℝ) - 0|, ?_⟩
  intro t ht s g hg hper hn
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun x ↦ (hg x).continuousAt
  have cp := continuous_iff_continuousAt.mpr fun x ↦ (P.dp x).continuousAt
  have cq := continuous_iff_continuousAt.mpr fun x ↦ (P.dq x).continuousAt
  have cr := P.cr
  have cs : Continuous (speed P t) := by unfold speed; fun_prop
  have cd : Continuous (remainder P t) := by
    unfold remainder
    refine Continuous.div ?_ ?_ (fun x ↦ pow_ne_zero _ (pow_ne_zero _ (speed_pos P ht x).ne'))
    all_goals fun_prop
  have ca := cg.const_mul (s ^ 2)
  have cb := (Complex.continuous_ofReal.comp cd).mul cg
  have h := integral_eq_sub_of_hasDerivAt (fun x _ ↦ primitive P ht s g hg x)
    ((ca.add cb).intervalIntegrable 0 2)
  rw [hper, show correction P t 2 = correction P t 0 by
    simp only [correction, speed, P.slope, P.curve],
    show speed P t 2 = speed P t 0 by simp only [speed, P.slope], sub_self,
    integral_add, integral_const_mul] at h
  · rw [← norm_pow, ← norm_mul, eq_neg_of_add_eq_zero_left h, norm_neg]
    apply norm_integral_le_of_norm_le_const
    intro x hx
    rw [norm_mul, hn, mul_one, Complex.norm_real]
    exact hC t ht x (Set.uIoc_subset_uIcc hx)
  · exact ca.intervalIntegrable _ _
  · exact cb.intervalIntegrable _ _

/-- Unnormalized positive-frequency phase for output and input mode indices. -/
def osc (i j : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (((((i : ℝ) + 1) * x + ((j : ℝ) + 1) * P.F x) * π : ℝ) * Complex.I)

lemma osc_period (i j : ℕ) : osc P i j 2 = osc P i j 0 := by
  unfold osc
  rw [P.period]
  push_cast
  have h := Complex.exp_int_mul_two_pi_mul_I ((i : ℤ) + j + 2)
  push_cast at h
  rw [show (((i : ℂ) + 1) * 2 + ((j : ℂ) + 1) * (P.F 0 + 2 : ℂ)) * π * Complex.I =
    (((i : ℂ) + 1) * 0 + ((j : ℂ) + 1) * P.F 0) * π * Complex.I +
      (i + j + 2 : ℂ) * (2 * π * Complex.I) by ring, Complex.exp_add, h, mul_one]

lemma osc_bound : ∃ C : ℝ, ∀ i j : ℕ,
    ((i : ℝ) + j + 2) ^ 2 * ‖∫ x in (0 : ℝ)..2, osc P i j x‖ ≤ C := by
  obtain ⟨B, hB⟩ := oscillation_bound P
  refine ⟨B / π ^ 2, ?_⟩
  intro i j
  let k : ℝ := i + (j : ℝ) + 2
  have hk : 0 < k := by unfold k; positivity
  let t : ℝ := (j + 1) / k
  have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by unfold t; positivity, (div_le_iff₀ hk).mpr (by unfold k; linarith)⟩
  let s : ℂ := (k : ℂ) * π * Complex.I
  have hd (x : ℝ) : HasDerivAt (osc P i j) (s * speed P t x * osc P i j x) x := by
    have h := (((((hasDerivAt_id' x).const_mul ((i : ℝ) + 1)).add
      ((P.dF x).const_mul ((j : ℝ) + 1))).mul_const π).ofReal_comp.mul_const Complex.I).cexp
    convert h using 1
    · rfl
    · simp only [osc, Pi.add_apply, speed, s, t]
      push_cast
      have hne : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
      field_simp
      unfold k
      push_cast
      ring
  have hb := hB t ht s _ hd (osc_period P i j) (fun _ ↦ Complex.norm_exp_ofReal_mul_I _)
  have hs : ‖s‖ = k * π := by
    simp [s, Complex.norm_real, Real.norm_of_nonneg hk.le, abs_of_pos pi_pos]
  rw [hs, mul_pow] at hb
  apply (le_div_iff₀ (by positivity : 0 < π ^ 2)).mpr
  change k ^ 2 * _ * _ ≤ _
  rwa [mul_right_comm]

/-!
## B. Mode energies
-/

variable {M : Mirror} (D : M.Slice)

/-- Agreement with the reflected rays on the actual readout interval. -/
def Matches : Prop :=
  ∀ x ∈ Set.uIcc (0 : ℝ) 2, M.phase D.n (D.s + D.b * x) = P.F x

lemma beta_eq (h : Matches P D) (i j : ℕ) :
    beta D i j = ((√((i : ℝ) + 1) : ℂ) / 2 / (√((j : ℝ) + 1) : ℂ)) *
      ∫ x in (0 : ℝ)..2, osc P i j x := by
  unfold beta
  rw [← integral_const_mul]
  apply integral_congr
  intro x hx
  dsimp only
  unfold kernel profile wave osc
  rw [h x hx, Complex.star_def, map_div₀, ← Complex.exp_conj, Complex.conj_ofReal]
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_natCast]
  rw [show ∀ a b c d : ℂ, a * b * (c / d) = a / d * (b * c) by intros; ring,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma channel_bound (h : Matches P D) : ∃ K : ℝ, 0 ≤ K ∧ ∀ i j : ℕ,
    channel D (i, j) ≤ K / (j + 1) / ((i : ℝ) + j + 2) ^ 2 := by
  obtain ⟨C, hC⟩ := osc_bound P
  have hp := D.pos
  have hh := ℏ_pos
  refine ⟨(ℏ : ℝ) * π / D.b * C ^ 2 / 4, by positivity, ?_⟩
  intro i j
  let k : ℝ := i + (j : ℝ) + 2
  have hk : 0 < k := by unfold k; positivity
  let A := ‖∫ x in (0 : ℝ)..2, osc P i j x‖
  have h₁ : ((i : ℝ) + 1) * (k * A) ≤ C := by
    calc
      _ ≤ k * (k * A) := mul_le_mul_of_nonneg_right (by unfold k; linarith)
        (mul_nonneg hk.le (norm_nonneg _))
      _ = k ^ 2 * A := by ring
      _ ≤ C := hC i j
  have h₂ := pow_le_pow_left₀ (by unfold A; positivity) h₁ 2
  change (ℏ : ℝ) * frequency D.b i * ‖beta D i j‖ ^ 2 ≤ _ / k ^ 2
  rw [beta_eq P D h, norm_mul, mul_pow, norm_div, norm_div, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _), Real.norm_of_nonneg (sqrt_nonneg _),
    div_pow, div_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  norm_num only [Complex.norm_ofNat]
  unfold frequency
  refine le_trans (b := (ℏ : ℝ) * π / D.b * (((i : ℝ) + 1) * (k * A)) ^ 2 / 4 /
    (j + 1) / k ^ 2) ?_ (by gcongr)
  apply le_of_eq
  unfold A
  field_simp

/-- A telescoping majorant for a fixed input index. -/
lemma majorant (n : ℕ) (a : ℝ) (ha : 1 ≤ a) :
    (∑ i ∈ Finset.range n, 1 / ((i : ℝ) + a) ^ 2) ≤ 2 / a := by
  have ht (i : ℕ) : 1 / ((i : ℝ) + a) ^ 2 ≤
      2 / ((i : ℝ) + a) - 2 / (((i + 1 : ℕ) : ℝ) + a) := by
    push_cast
    have h : 0 < a := by linarith
    field_simp
    linarith
  have h := Finset.sum_le_sum (s := Finset.range n) (fun i _ ↦ ht i)
  have he := Finset.sum_range_sub (fun i : ℕ => 2 / ((i : ℝ) + a)) n
  rw [Finset.sum_sub_distrib] at h he
  have hp : 0 < a := by linarith
  simp only [Nat.cast_zero, zero_add] at he
  linarith [show 0 ≤ 2 / ((n : ℝ) + a) by positivity]

/-- All channels are summable with no postulated decay of the coefficients. -/
lemma ultraviolet (h : Matches P D) : Summable (channel D) := by
  obtain ⟨K, hk, hb⟩ := channel_bound P D h
  refine summable_of_sum_le (channel_nonneg D) (c := K * 4) fun s ↦ ?_
  obtain ⟨n, hn⟩ := (window_cofinal.eventually (Filter.eventually_ge_atTop s)).exists
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hn
    (fun k _ _ ↦ channel_nonneg D k)) ?_
  unfold window
  rw [Finset.sum_product, Finset.sum_comm]
  refine le_trans (b := ∑ j ∈ Finset.range n, (2 * K) * (1 / ((j : ℝ) + 1) ^ 2)) ?_ ?_
  · apply Finset.sum_le_sum
    intro j _
    calc
      _ ≤ ∑ i ∈ Finset.range n, K / ((j : ℝ) + 1) * (1 / ((i : ℝ) + (j + 2)) ^ 2) := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [← add_assoc, mul_one_div] using hb i j
      _ ≤ K / ((j : ℝ) + 1) * (2 / (j + 2)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (majorant n _ (by linarith)) (by positivity)
      _ ≤ K / ((j : ℝ) + 1) * (2 / (j + 1)) := by gcongr; linarith
      _ = _ := by field_simp
  · rw [← Finset.mul_sum]
    have he := mul_le_mul_of_nonneg_left (majorant n 1 le_rfl) (by positivity : 0 ≤ 2 * K)
    linarith

/-- The square mode cutoffs used in the cavity model converge to the full sum. -/
lemma cutoff_limit (h : Matches P D) :
    Filter.Tendsto (fun n => ∑ k ∈ window n, channel D k) Filter.atTop
      (nhds (∑' k, channel D k)) :=
  (radiation_limit_iff D _).mpr (ultraviolet P D h).hasSum

lemma recurse (n : ℕ) (x : ℝ) :
    M.phase (n + 1) x = M.phase n (M.p x) + 2 := by
  rw [phase]
  split
  · rename_i h
    rw [M.initial _ h, M.phase_initial _ (by linarith [M.pos]), sub_div,
      mul_div_cancel_right₀ _ M.pos.ne']
    ring
  · rfl

lemma smooth_phase (hc : ContDiff ℝ 3 M.p) (hp : ∀ x, 0 < deriv M.p x) (n : ℕ) :
    ContDiff ℝ 3 (M.phase n) ∧ ∀ x, 0 < deriv (M.phase n) x := by
  induction n with
  | zero =>
    change ContDiff ℝ 3 (fun x : ℝ => x / M.a) ∧ _
    refine ⟨contDiff_id.div_const _, fun x ↦ ?_⟩
    change 0 < deriv (fun x : ℝ => x / M.a) x
    rw [((hasDerivAt_id' x).div_const M.a).deriv]
    exact div_pos one_pos M.pos
  | succ n ih =>
    rw [show M.phase (n + 1) = fun x => M.phase n (M.p x) + 2 from funext (recurse n)]
    refine ⟨(ih.1.comp hc).add contDiff_const, fun x ↦ ?_⟩
    have h := (((ih.1.differentiable (by decide) (M.p x)).hasDerivAt.comp x
      ((hc.differentiable (by decide) x).hasDerivAt)).add_const 2).deriv
    exact h.symm ▸ mul_pos (ih.2 (M.p x)) (hp x)

lemma match_deriv {f : ℝ → ℝ} {c : ℝ} (hf : Differentiable ℝ f)
    (h : ∀ x ∈ Set.uIcc (0 : ℝ) 2, f (x + 2) = f x + c) :
    ∀ x ∈ Set.uIcc (0 : ℝ) 2, deriv f (x + 2) = deriv f x := by
  intro x hx
  have hs := (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 2)) x
    (by simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] using hx)
  rw [← Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hs
  have h₁ : HasDerivAt (fun y => f (y + 2)) (deriv f (x + 2)) x := by
    simpa only [mul_one] using! (hf (x + 2)).hasDerivAt.comp x ((hasDerivAt_id' x).add_const 2)
  have h₂ : HasDerivWithinAt (fun y => f (y + 2)) (deriv f x) (Set.uIcc 0 2) x :=
    ((hf x).hasDerivAt.add_const c).hasDerivWithinAt.congr h (h x hx)
  exact (h₁.hasDerivWithinAt.derivWithin hs).symm.trans (h₂.derivWithin hs)

/-- A globally C³ null reflection map with strictly positive derivative suffices.
No separate regularity or matching assumption on the outgoing phase is needed. -/
lemma smooth_mirror (hc : ContDiff ℝ 3 M.p) (hp : ∀ x, 0 < deriv M.p x) :
    Summable (channel D) := by
  let F := fun x => M.phase (D.n + 1) (D.s + D.b * x)
  obtain ⟨hs, hd⟩ := smooth_phase hc hp (D.n + 1)
  have hf : ContDiff ℝ 3 F := hs.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have h₁ : ContDiff ℝ 2 (deriv F) := hf.deriv'
  have h₂ : ContDiff ℝ 1 (deriv (deriv F)) := h₁.deriv'
  have hpos (x : ℝ) : 0 < deriv F x := by
    have h := (hs.differentiable (by decide) (D.s + D.b * x)).hasDerivAt.comp x
      (((hasDerivAt_id' x).const_mul D.b).const_add D.s)
    exact h.deriv.symm ▸ mul_pos (hd _) (mul_pos D.pos one_pos)
  have hm (x : ℝ) (hx : x ∈ Set.uIcc (0 : ℝ) 2) :
      F x = M.phase D.n (D.s + D.b * x) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hx
    exact M.stable D.n 1 _ (by nlinarith [D.covers, D.pos, hx.2])
  have he (x : ℝ) (hx : x ∈ Set.uIcc (0 : ℝ) 2) : F (x + 2) = F x + 2 := by
    rw [hm x hx]
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hx
    unfold F
    rw [recurse, D.rest _ (by nlinarith [D.pos, hx.1])]
    ring_nf
  have ha := match_deriv (c := 2) (hf.differentiable (by decide)) he
  have hb := match_deriv (c := 0) (h₁.differentiable (by decide))
    (fun x hx ↦ by simpa using ha x hx)
  let Q : Lift := ⟨F, deriv F, deriv (deriv F), deriv (deriv (deriv F)),
    fun x ↦ (hf.differentiable (by decide) x).hasDerivAt,
    fun x ↦ (h₁.differentiable (by decide) x).hasDerivAt,
    fun x ↦ (h₂.differentiable (by decide) x).hasDerivAt,
    (contDiff_one_iff_deriv.mp h₂).2, hpos, by simpa using he 0 (by simp),
    by simpa using ha 0 (by simp), by simpa using hb 0 (by simp)⟩
  exact ultraviolet Q D fun x hx ↦ (hm x hx).symm

end
end QuantumMechanics.DynamicalCasimir.MirrorUltraviolet
