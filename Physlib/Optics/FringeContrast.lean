/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Fringe contrast and source concentration

Pairwise phase separation determines a sharp concentration bound for finite source arrays.

## i. Overview

Each incoherent point source contributes its flux times a unit phasor to the complex
visibility. The phase in radians may depend on the baseline and source. For planar
Fourier sampling it is minus two pi times their spatial frequency pairing.

At full contrast all emitting sources have identical phases modulo whole turns.
Near full contrast, a positive lower bound on squared phasor separation across
baselines bounds the flux outside the brightest source. Two equal sources certify
the best coefficient for each fixed array. All formulas avoid division by total flux.

## ii. Key results

- `Optics.FringeContrast.deficit_eq` decomposes the loss of squared contrast.
- `Optics.FringeContrast.full_iff` characterizes exact phase aliasing on the support.
- `Optics.FringeContrast.concentration_iff` characterizes all valid separation bounds.

## iii. Table of contents

- A. Complex visibility
- B. Full contrast
- C. Sharp concentration across baselines

## iv. References

- Thompson, Moran and Swenson, Interferometry and Synthesis in Radio Astronomy (2017).
  https://doi.org/10.1007/978-3-319-44431-4

-/

@[expose] public section

noncomputable section

namespace Optics.FringeContrast

open Complex

/-!

## A. Complex visibility

-/

variable {P K : Type*} [Fintype P]

/-- The unit complex response at phase `t` in radians. -/
def phasor (t : ℝ) : ℂ := exp (↑t * I)

/-- Complex visibility of a finite source distribution on one baseline. -/
def visibility (w θ : P → ℝ) : ℂ := ∑ i, (w i : ℂ) * phasor (θ i)

/-- Total flux squared minus the squared modulus of the visibility. -/
def deficit (w θ : P → ℝ) : ℝ := (∑ i, w i) ^ 2 - ‖visibility w θ‖ ^ 2

private lemma chord (s t : ℝ) :
    ‖phasor s - phasor t‖ ^ 2 =
      2 - 2 * (phasor s).re * (phasor t).re - 2 * (phasor s).im * (phasor t).im := by
  have unit (x : ℝ) : (phasor x).re * (phasor x).re + (phasor x).im * (phasor x).im = 1 := by
    rw [← normSq_apply, ← Complex.sq_norm, phasor, norm_exp_ofReal_mul_I, one_pow]
  rw [Complex.sq_norm, normSq_apply, sub_re, sub_im]
  linarith [unit s, unit t]

/-- The deficit is half the flux-weighted sum of squared chords over ordered pairs. -/
lemma deficit_eq (w θ : P → ℝ) :
    2 * deficit w θ = ∑ i, ∑ j, w i * w j * ‖phasor (θ i) - phasor (θ j)‖ ^ 2 := by
  rw [deficit, Complex.sq_norm, normSq_apply, pow_two]
  simp only [visibility, re_sum, im_sum, mul_re, mul_im,
    ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [chord]
  ring

/-!

## B. Full contrast

-/

/-- Phases giving identical responses differ by a whole number of turns. -/
lemma phasor_eq_iff (s t : ℝ) :
    phasor s = phasor t ↔ ∃ n : ℤ, s - t = n * (2 * Real.pi) := by
  have hd : phasor (s - t) = phasor s / phasor t := by
    rw [phasor, ofReal_sub, sub_mul, exp_sub]
    rfl
  rw [← div_eq_one_iff_eq (show phasor t ≠ 0 from exp_ne_zero _), ← hd]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff (s - t)).mp (by
      rw [phasor, exp_mul_I, ← ofReal_cos, ← ofReal_sin] at h
      simpa only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, zero_mul,
        sub_zero, add_zero, one_re] using congrArg Complex.re h)
    exact ⟨n, hn.symm⟩
  · rintro ⟨n, hn⟩
    rw [hn, phasor, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_int_mul_two_pi,
      show Real.sin (n * (2 * Real.pi)) = 0 by
        simpa using Real.sin_add_int_mul_two_pi 0 n]
    simp

/-- Zero deficit means phase agreement on all positive-flux pairs, including aliases. -/
lemma full_iff {w : P → ℝ} (hw : ∀ i, 0 ≤ w i) (θ : P → ℝ) :
    deficit w θ = 0 ↔ ∀ i j, 0 < w i → 0 < w j →
      ∃ n : ℤ, θ i - θ j = n * (2 * Real.pi) := by
  have pos (i j : P) : 0 ≤ w i * w j * ‖phasor (θ i) - phasor (θ j)‖ ^ 2 :=
    mul_nonneg (mul_nonneg (hw i) (hw j)) (sq_nonneg _)
  rw [← mul_eq_zero_iff_left (by norm_num : (2 : ℝ) ≠ 0), deficit_eq,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => pos i j)]
  simp only [Finset.mem_univ, forall_true_left,
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ => pos _ j)]
  constructor
  · intro h i j hi hj
    apply (phasor_eq_iff _ _).mp
    have hz := (mul_eq_zero.mp (h i j)).resolve_left (mul_pos hi hj).ne'
    simpa [sub_eq_zero] using hz
  · intro h i j
    rcases (hw i).eq_or_lt with hi | hi
    · simp [← hi]
    rcases (hw j).eq_or_lt with hj | hj
    · simp [← hj]
    rw [(phasor_eq_iff _ _).mpr (h i j hi hj)]
    simp

/-!

## C. Sharp concentration across baselines

-/

/-- Full contrast in a separating array forces at most one emitting location. -/
lemma unique_of_full {w : P → ℝ} (hw : ∀ i, 0 ≤ w i) (θ : K → P → ℝ)
    (hs : ∀ i j, (∀ k, ∃ n : ℤ, θ k i - θ k j = n * (2 * Real.pi)) → i = j)
    (hf : ∀ k, deficit w (θ k) = 0) {i j : P} (hi : 0 < w i) (hj : 0 < w j) :
    i = j :=
  hs i j fun k => (full_iff hw (θ k)).mp (hf k) i j hi hj

variable [Fintype K]

/-- Squared chord distances added across all measured baselines. -/
def separation (θ : K → P → ℝ) (i j : P) : ℝ :=
  ∑ k, ‖phasor (θ k i) - phasor (θ k j)‖ ^ 2

/-- Total deficit as a quadratic form in the source fluxes. -/
lemma array_deficit (w : P → ℝ) (θ : K → P → ℝ) :
    2 * ∑ k, deficit w (θ k) = ∑ i, ∑ j, w i * w j * separation θ i j := by
  simp only [Finset.mul_sum, deficit_eq, separation]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- If every pair is separated by at least `d` in squared chord distance, the measured
deficit controls the flux outside a brightest source. Take `M` to be its flux. -/
lemma concentration (θ : K → P → ℝ) {d M : ℝ} (hd : 0 ≤ d)
    (hs : ∀ i j, i ≠ j → d ≤ separation θ i j)
    (w : P → ℝ) (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, w i ≤ M) :
    d * (∑ i, w i) * ((∑ i, w i) - M) ≤ 2 * ∑ k, deficit w (θ k) := by
  classical
  rw [array_deficit, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have he := Finset.sum_erase_add Finset.univ w (Finset.mem_univ i)
  calc
    _ ≤ d * w i * ∑ j ∈ Finset.univ.erase i, w j :=
      mul_le_mul_of_nonneg_left (by linarith [hm i]) (mul_nonneg hd (hw i))
    _ ≤ ∑ j ∈ Finset.univ.erase i, w i * w j * separation θ i j := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      rw [mul_assoc, mul_comm d]
      exact mul_le_mul_of_nonneg_left (hs i j (Finset.mem_erase.mp hj).1.symm)
        (mul_nonneg (hw i) (hw j))
    _ = _ := by
      symm
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simp [separation]

/-- Two unit sources attain exactly the separation of their locations. -/
lemma binary_deficit [DecidableEq P] (θ : K → P → ℝ) (i j : P) :
    (∑ k, deficit (fun p => (if p = i then 1 else 0) + (if p = j then 1 else 0)) (θ k)) =
      separation θ i j := by
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  rw [array_deficit]
  simp [add_mul, mul_add, Finset.sum_add_distrib, ite_mul, mul_ite, separation,
    norm_sub_rev (phasor (θ _ j)) (phasor (θ _ i)), two_mul]

/-- The largest uniform concentration coefficient is determined by the closest pair.
Testing only equal binary sources is sufficient for every nonnegative flux distribution. -/
lemma concentration_iff (θ : K → P → ℝ) {d : ℝ} (hd : 0 ≤ d) :
    (∀ (w : P → ℝ) (M : ℝ), (∀ i, 0 ≤ w i) → (∀ i, w i ≤ M) →
      d * (∑ i, w i) * ((∑ i, w i) - M) ≤ 2 * ∑ k, deficit w (θ k)) ↔
    ∀ i j, i ≠ j → d ≤ separation θ i j := by
  classical
  refine ⟨?_, fun hs w _ hw hm => concentration θ hd hs w hw hm⟩
  intro h i j hij
  let w : P → ℝ := fun p => (if p = i then 1 else 0) + (if p = j then 1 else 0)
  have hw (p : P) : 0 ≤ w p := by unfold w; split_ifs <;> norm_num
  have hm (p : P) : w p ≤ 1 := by
    by_cases hi : p = i
    · simp [w, hi, hij]
    · simp [w, hi]; split <;> norm_num
  have he := h w 1 hw hm
  have hf : ∑ p, w p = 2 := by simp [w, Finset.sum_add_distrib]; norm_num
  rw [hf, show ∑ k, deficit w (θ k) = separation θ i j from binary_deficit θ i j] at he
  linarith

end Optics.FringeContrast

end
