/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.AdaptiveCompleteness
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.AdditiveStopping
public import Mathlib.Data.Nat.Log

/-!
# Rational MLSI brackets from calibrated finite tests

A passing midpoint can overshoot by the calibration error. Store the raw
midpoint and subtract that error only once at the end. The number of calls
is explicit. Existence of sufficient grid depth uses the uniform cover and
does not give a computable depth selector.
-/

@[expose] public section
open Finset Filter
namespace QuantumRelaxation.Grid
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

/-- Bisect with a fixed Boolean comparison. -/
def bisect (test : ℚ → Bool) : ℕ → ℚ → ℚ → ℚ × ℚ
  | 0, l, u => (l,u)
  | n+1, l, u =>
    let a := (l+u)/2
    if test a then bisect test n a u else bisect test n l a

lemma bisect_width (test : ℚ → Bool) (n : ℕ) (l u : ℚ) :
    (bisect test n l u).2 - (bisect test n l u).1 = (u-l)/2^n := by
  induction n generalizing l u with
  | zero => simp [bisect]
  | succ n ih =>
    simp only [bisect,pow_succ]
    split <;> rw [ih] <;> ring

lemma bisect_bounds {test : ℚ → Bool} {α d : ℝ}
    (hp : ∀ a, test a = true → (a : ℝ) ≤ α + d)
    (hf : ∀ a, test a = false → α ≤ (a : ℝ))
    (n : ℕ) {l u : ℚ} (hl : (l : ℝ) ≤ α + d) (hu : α ≤ (u : ℝ)) :
    ((bisect test n l u).1 : ℝ) ≤ α + d ∧ α ≤ ((bisect test n l u).2 : ℝ) := by
  induction n generalizing l u with
  | zero => exact ⟨hl,hu⟩
  | succ n ih =>
    simp only [bisect]
    split
    · rename_i h
      exact ih (hp _ h) hu
    rename_i h
    exact ih hl (hf _ (by rwa [← Bool.not_eq_true]))

/-- Enough comparisons to leave strictly less than half the tolerance. -/
def rounds (width ε : ℚ) := Nat.log 2 ⌊2*width/ε⌋₊ + 1

lemma rounds_spec (width : ℚ) {ε : ℚ} (he : 0 < ε) :
    width / 2 ^ rounds width ε < ε/2 := by
  have h : ⌊2*width/ε⌋₊ < 2 ^ rounds width ε :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have hh : 2*width/ε < (2:ℚ)^rounds width ε := by
    exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.succ_le_of_lt h)
  rw [div_lt_iff₀ he] at hh
  rw [div_lt_iff₀ (by positivity : (0:ℚ) < 2 ^ rounds width ε)]
  linarith

variable (q : ι → ℚ) (r : ι → ι → ℚ)

/-- Executable interval at the supplied depth. Soundness needs calibration. -/
def bracketAt (ε : ℚ) (n : ℕ) :=
  let l := multiscale q r
  let u := upperCut q r
  let b := bisect (level q r · n) (rounds (u-l) ε) l u
  (max l (b.1 - ε/2),b.2)

lemma bracket_width {ε : ℚ} (he : 0 < ε) (n : ℕ) :
    (bracketAt q r ε n).2 - (bracketAt q r ε n).1 < ε := by
  let l := multiscale q r
  let u := upperCut q r
  let b := bisect (level q r · n) (rounds (u-l) ε) l u
  have h : b.2 - b.1 < ε/2 := (bisect_width _ _ _ _).trans_lt (rounds_spec (u-l) he)
  change b.2 - max l (b.1 - ε/2) < ε
  linarith only [h,le_max_right l (b.1 - ε/2)]

variable {q r} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : OrthonormalBasis ι ℂ H)
local notation "Q" => (fun i => (q i : ℝ))
local notation "R" => (fun i j => (r i j : ℝ))
variable (hq : ∀ i, 0 < q i) (hb : ∀ i j, q i * r i j = q j * r j i)
variable (hn : ∑ i, q i = 1) (hr : ∀ i j, 0 ≤ r i j)
include hq hb hn hr

lemma bracket_sound {ε : ℚ} (he : 0 < ε) {n : ℕ}
    (hp : ∀ a, level q r a n = true → (a : ℝ) ≤ optimum e Q R + ε/2) :
    ((bracketAt q r ε n).1 : ℝ) ≤ optimum e Q R ∧
    optimum e Q R ≤ ((bracketAt q r ε n).2 : ℝ) := by
  have hf (a) (h : level q r a n = false) :=
    ((refutation_iff e q r hq hn hr hb a).mp ⟨n,h⟩).le
  have hl := multiscale_sound e hq hb hn hr
  have hu := upper_sound_cuts e hq hb hn hr
  have he' : 0 < (ε : ℝ) := by exact_mod_cast he
  obtain ⟨h1,h2⟩ := bisect_bounds (test := (level q r · n)) hp hf
    (rounds (upperCut q r - multiscale q r) ε) (hl.trans (le_add_of_nonneg_right
      (by positivity))) hu
  refine ⟨?_,h2⟩
  simp only [bracketAt,Rat.cast_max,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,max_le_iff]
  exact ⟨hl,sub_le_iff_le_add.mpr h1⟩

/-- For every positive tolerance, all sufficiently deep runs give valid
two-sided certificates, including for reducible chains. -/
lemma eventual_brackets {ε : ℚ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ((bracketAt q r ε n).1 : ℝ) ≤ optimum e Q R ∧
      optimum e Q R ≤ ((bracketAt q r ε n).2 : ℝ) ∧
      (bracketAt q r ε n).2 - (bracketAt q r ε n).1 < ε := by
  let B := budget (realRates r)
  have hB : 0 ≤ B := sum_nonneg fun k _ => (show 0 ≤ (r k.1 k.2 : ℝ) by exact_mod_cast hr _ _)
  have he' : 0 < (ε : ℝ) := by exact_mod_cast he
  have hd : 0 < (ε : ℝ) / 2 / (B+1) := by positivity
  filter_upwards [uniform_window e q hq hn hd] with n hw
  have hp (a) (ha : level q r a n = true) : (a : ℝ) ≤ optimum e Q R + ε/2 := by
    apply le_trans (hw r hr hb a ha)
    apply add_le_add_right
    change (ε : ℝ)/2/(B+1) * B ≤ (ε : ℝ)/2
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < B+1)]
    linarith
  exact ⟨(bracket_sound e hq hb hn hr he hp).1,
    (bracket_sound e hq hb hn hr he hp).2,bracket_width q r he n⟩

end QuantumRelaxation.Grid
