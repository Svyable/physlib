/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.EntropyTests

/-!
# Exact rational evaluation of quantum entropy tests

Gaussian rational arithmetic computes all overlaps without choosing eigenvectors.

## i. Overview

An update acts on one column at a time. Parseval identifies the rational
dot product with its Hilbert-space interpretation, including the zero gate.

## ii. Key results

- `column_correct` identifies the rational coordinates of every generated frame.
- `overlap_correct` and `probability_correct` give exact rational state data.

## iii. Table of contents

- A. Gaussian rationals
- B. Matrix columns

## iv. References

The rank-one update convention follows RationalFrames.
-/

@[expose] public section
open Finset
open scoped ComplexConjugate
namespace QuantumRelaxation.Grid

/-! ## A. Gaussian rationals -/

/-- Real and imaginary parts. -/
abbrev Pair := ℚ × ℚ

/-- Gaussian rational multiplication. -/
def times (x y : Pair) : Pair :=
  (x.1*y.1 - x.2*y.2, x.1*y.2 + x.2*y.1)

/-- Squared magnitude. -/
def squared (x : Pair) : ℚ := x.1*x.1 + x.2*x.2

/-- Gaussian rational division with zero convention. -/
def divide (x y : Pair) : Pair :=
  ((x.1*y.1 + x.2*y.2) / squared y, (x.2*y.1 - x.1*y.2) / squared y)

/-- Interpret a pair as a complex number. -/
noncomputable def embed (x : Pair) : ℂ := x.1 + (x.2 : ℂ) * Complex.I

private lemma re (x : Pair) : (embed x).re = x.1 := by simp [embed]
private lemma im (x : Pair) : (embed x).im = x.2 := by simp [embed]

private lemma mul_ok (x y : Pair) : embed (times x y) = embed x * embed y := by
  apply Complex.ext <;> simp [times,re,im,Complex.mul_re,Complex.mul_im]

private lemma square_ok (x : Pair) : (squared x : ℝ) = ‖embed x‖ ^ 2 := by
  simp [squared,← Complex.normSq_eq_norm_sq, Complex.normSq_apply,re,im]

private lemma div_ok (x y : Pair) : embed (divide x y) = embed x / embed y := by
  apply Complex.ext <;> simp [re,im,divide,squared,Complex.div_re,Complex.div_im,Complex.normSq_apply,add_div,sub_div]

variable {ι : Type*} [Fintype ι]

/-- Conjugate-linear dot product. -/
def dot (v x : ι → Pair) : Pair := ∑ i, times ((v i).1,-(v i).2) (x i)

private lemma dot_ok (v x : ι → Pair) :
    embed (dot v x) = ∑ i, conj (embed (v i)) * embed (x i) := by
  have hs (f : ι → Pair) : embed (∑ i, f i) = ∑ i, embed (f i) := by
    apply Complex.ext <;> simp [re,im,Prod.fst_sum,Prod.snd_sum]
  rw [dot,hs]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_ok]
  congr 1
  apply Complex.ext <;> simp [re,im]

/-! ## B. Matrix columns -/

/-- One unitary update in coordinates. -/
def applyGate (g : Gate ι) (x : ι → Pair) (i : ι) : Pair :=
  x i - times (divide (dot g.1 x) ((dot g.1 g.1).1/2,g.2)) (g.1 i)

/-- Column a after the given word, evaluated in Gaussian rational arithmetic. -/
def column [DecidableEq ι] : List (Gate ι) → ι → ι → ℚ × ℚ
  | [], a, i => if i = a then (1,0) else (0,0)
  | g :: w, a, i => applyGate g (column w a) i

/-- Squared overlap of energy state i and spectral state a. -/
def overlap [DecidableEq ι] (c : Code ι) (i a : ι) := squared (column c.1 a i)

/-- Exact normalized eigenvalue. -/
def probability (c : Code ι) (a : ι) := positive (c.2 a) / ∑ i, positive (c.2 i)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : OrthonormalBasis ι ℂ H)

private lemma coordinates (v : ι → Pair) (i : ι) :
    inner ℂ (e i) (vector e v) = embed (v i) := by
  classical
  simp [vector,embed,inner_sum,inner_smul_right,orthonormal_iff_ite.mp e.orthonormal]

private lemma inner_ok (v x : ι → Pair) (u : H)
    (hu : ∀ i, embed (x i) = inner ℂ (e i) u) :
    embed (dot v x) = inner ℂ (vector e v) u := by
  rw [dot_ok,← e.sum_inner_mul_inner (vector e v) u]
  simp only [hu, ← inner_conj_symm (vector e v) (e _),coordinates]

private lemma pole_ok (g : Gate ι) :
    embed ((dot g.1 g.1).1/2,g.2) = pole (vector e g.1) g.2 := by
  have h := inner_ok e g.1 g.1 (vector e g.1) (fun i => (coordinates e _ i).symm)
  rw [inner_self_eq_norm_sq_to_K] at h
  have ha := congrArg Complex.re h
  rw [re] at ha
  rw [pole,inner_self_eq_norm_sq_to_K]
  simp only [embed, Rat.cast_div, Rat.cast_ofNat]
  change ((dot g.1 g.1).1 : ℂ) / 2 + (g.2 : ℂ) * Complex.I =
    (‖vector e g.1‖ : ℂ) ^ 2 / 2 + ((g.2 : ℝ) : ℂ) * Complex.I
  change ((dot g.1 g.1).1 : ℝ) = ((‖vector e g.1‖ : ℂ) ^ 2).re at ha
  rw [← Complex.ofReal_ratCast (dot g.1 g.1).1,ha,← Complex.ofReal_pow,Complex.ofReal_re,
    Complex.ofReal_ratCast]

variable [DecidableEq ι]

lemma column_correct (w : List (Gate ι)) (a i : ι) :
    embed (column w a i) = inner ℂ (e i) (frame e w a) := by
  induction w generalizing i with
  | nil =>
    by_cases h : i = a <;> simp [frame,column,orthonormal_iff_ite.mp e.orthonormal,h,embed]
  | cons g w ih =>
    have hs (x y : Pair) : embed (x - y) = embed x - embed y := by
      apply Complex.ext <;> simp [re,im]
    rw [column,applyGate,hs,mul_ok,div_ok,pole_ok e,inner_ok e _ _ _ ih,ih,frame,rotate_apply,
      turn,inner_sub_right,inner_smul_right,coordinates]

lemma overlap_correct [Nonempty ι] (c : Code ι) (i a : ι) :
    (overlap c i a : ℝ) = weights e (state e c) i a := by
  rw [overlap,square_ok,column_correct e]
  rfl

omit [DecidableEq ι] in
lemma probability_correct [Nonempty ι] (c : Code ι) (a : ι) :
    (probability c a : ℝ) = (state e c).p a := by simp [probability,state]

end QuantumRelaxation.Grid
