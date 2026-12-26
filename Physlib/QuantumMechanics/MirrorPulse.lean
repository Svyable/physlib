/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.QuantumMechanics.MovingCavity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Photon production by a mirror pulse

A sinusoidal displacement in null coordinates has a summable radiation spectrum.

## i. Overview

The incoming and outgoing travel times are one. During a single round trip the
retarded coordinate has a sinusoidal perturbation. We derive a Fourier recurrence
from the phase derivative. Iteration controls the ultraviolet tail without a cutoff.

## ii. Key results

- `recurrence` couples Fourier orders separated by two.
- `production` proves finite strictly positive total radiation.

## iii. Table of contents

- A. Mirror trajectory
- B. Fourier recurrence
- C. Energy spectrum

## iv. References

- None.
-/

@[expose] public section

namespace QuantumMechanics.DynamicalCasimir.MirrorPulse
open Real Constants Mirror intervalIntegral
noncomputable section

/-!
## A. Mirror trajectory
-/

/-- Clamp the driving coordinate to one round trip. -/
def clip (x : ℝ) := min (max (x - 1) 0) 2

/-- Retarded null coordinate as a function of the advanced coordinate. -/
def ray (u : ℝ) := u - 2 + sin (2 * π * clip u) / (64 * π)

lemma ray_mono : StrictMono ray := by
  intro x y h
  have hc : |clip x - clip y| ≤ y - x := by
    rw [abs_le]
    unfold clip
    simp only [min_def, max_def]
    split_ifs <;> constructor <;> linarith
  have hs := Real.abs_sin_sub_sin_le (2 * π * clip x) (2 * π * clip y)
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at hs
  have ht := (le_abs_self _).trans (hs.trans (mul_le_mul_of_nonneg_left hc
    (by positivity : 0 ≤ 2 * π)))
  unfold ray
  field_simp
  nlinarith [mul_pos pi_pos (sub_pos.mpr h)]

lemma rest (u : ℝ) (hu : 3 ≤ u) : ray u = u - 2 := by
  unfold ray clip
  rw [min_eq_right ((show 2 ≤ u - 1 by linarith).trans (le_max_left _ _)),
    show 2 * π * 2 = 2 * π + 2 * π by ring, sin_add_two_pi, sin_two_pi]
  ring

/-- Static before and after the pulse. -/
def wall : Mirror where
  a := 1
  pos := one_pos
  p := ray
  cont := by unfold ray clip; fun_prop
  mono := ray_mono
  initial u hu := by simp [ray, clip, max_eq_right (sub_nonpos.mpr hu)]
  gap := 1
  gap_pos := one_pos
  step u := by
    unfold ray
    have h : sin (2 * π * clip u) / (64 * π) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [sin_le_one (2 * π * clip u), two_le_pi]
    linarith

/-- Read out the field at time two. -/
def out : wall.Slice where
  s := 1
  b := 1
  pos := one_pos
  rest u hu := by rw [mul_one]; exact rest u (by linarith)
  n := 2
  covers := by norm_num [wall]

lemma phase_eq (x : ℝ) (hx : x ∈ Set.uIcc (0 : ℝ) 2) :
    wall.phase out.n (out.s + out.b * x) = 1 + x + sin (2 * π * x) / (64 * π) := by
  rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 2)] at hx
  obtain ⟨h₀, h₂⟩ := hx
  have hr := wall.reflection 2 (1 + x) (by norm_num [wall]; linarith)
  have hp : wall.p (1 + x) ≤ wall.a := by
    change ray _ ≤ 1
    exact (ray_mono.monotone (show 1 + x ≤ 3 by linarith)).trans (by rw [rest 3 le_rfl]; norm_num)
  rw [wall.phase_initial _ hp] at hr
  change wall.phase 2 (1 + 1 * x) = _
  rw [one_mul, hr]
  simp only [wall, ray, clip, add_sub_cancel_left, max_eq_left h₀, min_eq_left h₂]
  ring

/-!
## B. Fourier recurrence
-/

/-- Fourier integrand with the constant output phase removed. -/
def wavelet (k j : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (((k * π * x + j * sin (2 * π * x) / 64 : ℝ) : ℂ) * Complex.I)

/-- Unnormalized Fourier integral. -/
def coeff (k j : ℕ) := ∫ x in (0 : ℝ)..2, wavelet k j x

lemma wavelet_cont (k j : ℕ) : Continuous (wavelet k j) := by unfold wavelet; fun_prop

lemma coeff_bound (k j : ℕ) : ‖coeff k j‖ ≤ 2 := by
  unfold coeff
  simpa using norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2)
    (f := wavelet k j) (C := 1) (fun x _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)

lemma sidebands (k j : ℕ) (x : ℝ) :
    wavelet (k + 2) j x * (2 * (Real.cos (2 * π * x) : ℂ)) =
      wavelet (k + 4) j x + wavelet k j x := by
  unfold wavelet
  rw [Complex.ofReal_cos, Complex.cos, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0),
    mul_add, ← Complex.exp_add, ← Complex.exp_add]
  push_cast
  congr 2 <;> ring

lemma wavelet_deriv (k j : ℕ) (x : ℝ) :
    HasDerivAt (wavelet (k + 2) j)
      ((π * Complex.I) * (((k : ℂ) + 2) * wavelet (k + 2) j x +
        (j : ℂ) / 64 * (wavelet (k + 4) j x + wavelet k j x))) x := by
  have h := hasDerivAt_id' x
  have hs := ((h.const_mul (2 * π)).sin.const_mul (j : ℝ)).div_const 64
  have hd := (((h.const_mul (((k + 2 : ℕ) : ℝ) * π)).add hs).ofReal_comp.mul_const
    Complex.I).cexp
  rw [← sidebands]
  convert hd using 1
  · rfl
  simp only [Pi.add_apply]
  unfold wavelet
  push_cast
  ring

lemma periodic (k j : ℕ) : wavelet k j 2 = wavelet k j 0 := by
  unfold wavelet
  rw [show 2 * π * 2 = 2 * π + 2 * π by ring, sin_add_two_pi, sin_two_pi]
  simp only [mul_zero, sin_zero, zero_div, add_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero]
  push_cast
  rw [show (k : ℂ) * π * 2 * Complex.I = k * (2 * π * Complex.I) by ring,
    Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow]

/-- Integrating a total derivative relates the two adjacent sidebands. -/
lemma recurrence (k j : ℕ) :
    ((k : ℂ) + 2) * coeff (k + 2) j =
      -((j : ℂ) / 64 * (coeff (k + 4) j + coeff k j)) := by
  have h₁ := (wavelet_cont (k + 2) j).const_mul ((k : ℂ) + 2)
  have h₂ := ((wavelet_cont (k + 4) j).add (wavelet_cont k j)).const_mul ((j : ℂ) / 64)
  have h := integral_eq_sub_of_hasDerivAt (a := 0) (b := 2)
    (fun x _ ↦ wavelet_deriv k j x)
    (((h₁.add h₂).const_mul (π * Complex.I)).intervalIntegrable 0 2)
  rw [periodic, sub_self, integral_const_mul, integral_add, integral_const_mul,
    integral_const_mul, integral_add] at h
  · exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_left
      (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero))
  · exact (wavelet_cont _ _).intervalIntegrable _ _
  · exact (wavelet_cont _ _).intervalIntegrable _ _
  · exact h₁.intervalIntegrable _ _
  · exact h₂.intervalIntegrable _ _

lemma step_bound (k j : ℕ) (hj : j ≤ 2 * (k + 2)) (B : ℝ)
    (ha : ‖coeff k j‖ ≤ B) (hb : ‖coeff (k + 4) j‖ ≤ B) :
    ‖coeff (k + 2) j‖ ≤ B / 16 := by
  have he := congrArg norm (recurrence k j)
  rw [norm_mul, norm_neg, norm_mul, norm_div, Complex.norm_natCast,
    show ‖(64 : ℂ)‖ = 64 by norm_num,
    show ‖(k : ℂ) + 2‖ = (k : ℝ) + 2 by
      simpa using (Complex.norm_real ((k : ℝ) + 2)).trans
        (Real.norm_of_nonneg (by positivity))] at he
  have ht := (norm_add_le (coeff (k+4) j) (coeff k j)).trans (add_le_add hb ha)
  have hj' : (j : ℝ) ≤ 2 * ((k : ℝ) + 2) := by exact_mod_cast hj
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (k : ℝ) + 2)
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) j),
    mul_le_mul_of_nonneg_right hj' ((norm_nonneg _).trans ha)]

lemma iterate_bound (n k j : ℕ) (hk : 4 * n ≤ k) (hj : j + 4 * n ≤ 2 * k) :
    ‖coeff k j‖ ≤ 2 / 16 ^ n := by
  induction n generalizing k with
  | zero => simpa using coeff_bound k j
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rw [pow_succ, show 2 / (16 ^ n * 16 : ℝ) = 2 / 16 ^ n / 16 by ring]
    exact step_bound m j (by omega) _ (ih m (by omega) (by omega))
      (ih (m + 4) (by omega) (by omega))

/-- Exponential suppression on the positive frequency cone. -/
lemma exponential (k j : ℕ) (hj : j ≤ k) :
    ‖coeff k j‖ ≤ 16 * (1 / 2 : ℝ) ^ k := by
  refine (iterate_bound (k / 4) k j (by omega) (by omega)).trans ?_
  have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (show k ≤ 4 * (k / 4) + 3 by omega)
  rw [pow_add, pow_mul] at h
  rw [one_div, inv_pow, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith

lemma mean_lower : 1 ≤ ‖coeff 0 1‖ := by
  have h : ‖∫ x in (0 : ℝ)..2, (wavelet 0 1 x - 1)‖ ≤ 1 := by
    refine (norm_integral_le_of_norm_le_const (C := 1/2) ?_).trans (by norm_num)
    intro x _
    unfold wavelet
    simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul]
    have hu : ‖((sin (2 * π * x) / 64 : ℝ) : ℂ) * Complex.I‖ ≤ 1 / 64 := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
      exact div_le_div_of_nonneg_right (abs_sin_le_one _) (by norm_num)
    exact (Complex.norm_exp_sub_one_le (hu.trans (by norm_num))).trans (by linarith)
  rw [integral_sub ((wavelet_cont 0 1).intervalIntegrable _ _) intervalIntegrable_const,
    integral_const] at h
  norm_num [Complex.real_smul] at h
  change ‖coeff 0 1 - 2‖ ≤ 1 at h
  have ht := norm_sub_norm_le (2 : ℂ) (coeff 0 1)
  rw [norm_sub_rev] at ht
  norm_num at ht
  linarith

lemma first_ne : coeff 2 1 ≠ 0 := by
  intro hz
  have h := recurrence 0 1
  norm_num [hz] at h
  have he : coeff 0 1 = -coeff 4 1 := by linear_combination h
  have hl := mean_lower
  rw [he, norm_neg] at hl
  linarith [iterate_bound 1 4 1 (by decide) (by decide)]

/-!
## C. Energy spectrum
-/

/-- Constant amplitude and phase from the initial static normalization. -/
def scale (i j : ℕ) : ℂ := (√((i : ℝ) + 1) : ℂ) / 2 /
  (√((j : ℝ) + 1) : ℂ) * Complex.exp (((j : ℂ) + 1) * π * Complex.I)

/-- Identify the actual creation coefficient of the moving mirror. -/
lemma beta_eq (i j : ℕ) : beta out i j =
    scale i j * coeff (i + j + 2) (j + 1) := by
  unfold beta coeff
  rw [← integral_const_mul]
  apply integral_congr
  intro x hx
  dsimp only
  unfold kernel profile wave scale wavelet
  rw [phase_eq x hx, Complex.star_def, map_div₀, ← Complex.exp_conj, Complex.conj_ofReal]
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_natCast]
  rw [show ∀ a b c d : ℂ, a * b * (c / d) = a / d * (b * c) by intros; ring,
    mul_assoc _ (Complex.exp _) (Complex.exp _), ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

lemma scale_sq (i j : ℕ) : ‖scale i j‖ ^ 2 = ((i : ℝ) + 1) / 4 / (j + 1) := by
  have h : ‖Complex.exp (((j : ℂ) + 1) * π * Complex.I)‖ = 1 := by
    simpa using Complex.norm_exp_ofReal_mul_I (((j : ℝ) + 1) * π)
  unfold scale
  rw [norm_mul, h, mul_one, norm_div, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (sqrt_nonneg _), Real.norm_of_nonneg (sqrt_nonneg _),
    div_pow, div_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  norm_num

lemma photon_pos : 0 < channel out (0, 0) := by
  have hs : scale 0 0 ≠ 0 := by
    intro h
    have ht := scale_sq 0 0
    norm_num [h] at ht
  have hb : beta out 0 0 ≠ 0 := by
    rw [beta_eq]
    exact mul_ne_zero hs first_ne
  change 0 < (ℏ : ℝ) * frequency 1 0 * ‖beta out 0 0‖ ^ 2
  exact mul_pos (mul_pos ℏ_pos (by unfold frequency; positivity))
    (sq_pos_of_pos (norm_pos_iff.mpr hb))

/-- A separable geometric majorant, with the energy weight included. -/
lemma tail_bound (i j : ℕ) :
    channel out (i,j) ≤ 16 * (ℏ : ℝ) * π *
      ((((i + 1 : ℕ) : ℝ) ^ 2 * (1 / 4 : ℝ) ^ (i + 1)) * (1 / 4 : ℝ) ^ j) := by
  change (ℏ : ℝ) * frequency 1 i * ‖beta out i j‖ ^ 2 ≤ _
  rw [beta_eq, norm_mul, mul_pow, scale_sq]
  unfold frequency
  have hs : ((i : ℝ) + 1) / 4 / (j + 1) ≤ ((i : ℝ) + 1) / 4 :=
    div_le_self (by positivity) (by simp)
  have ht := pow_le_pow_left₀ (norm_nonneg _) (exponential (i + j + 2) (j + 1) (by omega)) 2
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul hs ht (sq_nonneg _)
    (by positivity)) (mul_nonneg ℏ_nonneg (by positivity)))
  apply le_of_eq
  rw [mul_pow, ← pow_mul, mul_comm (i + j + 2), pow_mul,
    show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, pow_add, pow_add, pow_succ]
  push_cast
  ring

/-- Ultraviolet convergence for both mode indices simultaneously. -/
lemma ultraviolet : Summable (channel out) := by
  have hi := (summable_nat_add_iff 1).mpr (summable_pow_mul_geometric_of_norm_lt_one
    2 (r := (1 / 4 : ℝ)) (by norm_num))
  have hj := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
  have hs := hi.mul_of_nonneg hj (fun i ↦ by dsimp; positivity) (fun j ↦ by dsimp; positivity)
  exact Summable.of_nonneg_of_le (channel_nonneg out) (fun p ↦ tail_bound p.1 p.2)
    (hs.mul_left (16 * (ℏ : ℝ) * π))

/-- The finite energy readings converge to a strictly positive value. -/
lemma production : ∃ E : ℝ, 0 < E ∧ Filter.Tendsto
    (fun n => ∑ k ∈ window n, channel out k) Filter.atTop (nhds E) :=
  ⟨_, ultraviolet.tsum_pos (channel_nonneg out) (0, 0) photon_pos,
    (radiation_limit_iff out _).mpr ultraviolet.hasSum⟩

end
end QuantumMechanics.DynamicalCasimir.MirrorPulse
