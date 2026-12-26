/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringCardinality

/-!
# Support of three unbiased signs

The three pair moments determine the smallest support of a joint law of fair signs.

## i. Overview

The only remaining moment is the expectation of the product of all three signs.
It can range between the two signs of the smallest opposite-pair weight. Choose
the positive endpoint. The resulting support injects into the support of any other
law, possibly after reversing all signs.

## ii. Key results

- `Steering.corner_sum` computes the mass at a vertex from seven moments.
- `Steering.corner_bound` bounds the cardinality of every realization.

## iii. Table of contents

- A. The extremal distribution
- B. Moment inversion
- C. Support bound

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

/-! ## A. The extremal distribution -/

/-- The two values of a fair sign. -/
def spin (i : Bool) : ℝ := if i then 1 else -1

/-- Four times the probability of the lightest opposite pair. -/
def skewLimit (u v w : ℝ) : ℝ :=
  min (min (1 + u + v + w) (1 + u - v - w)) (min (1 - u + v - w) (1 - u - v + w))

/-- Eight times a corner probability at given pair moments and triple moment. -/
def corner (u v w d x y z : ℝ) : ℝ :=
  1 + x * y * u + x * z * v + y * z * w + x * y * z * d

/-- The endpoint law at the largest possible triple moment. -/
def cornerWeight (u v w : ℝ) (i : Bool × Bool × Bool) : ℝ :=
  corner u v w (skewLimit u v w) (spin i.1) (spin i.2.1) (spin i.2.2) / 8

/-- The number of labels surviving at the endpoint. -/
def cornerCount (u v w : ℝ) : ℕ :=
  Fintype.card {i // 0 < cornerWeight u v w i}

lemma spin_injective : Function.Injective spin := by
  intro i j
  cases i <;> cases j <;> norm_num [spin]

lemma corner_floor (u v w : ℝ) (i : Bool × Bool × Bool) :
    skewLimit u v w ≤ 1 + spin i.1 * spin i.2.1 * u + spin i.1 * spin i.2.2 * v +
      spin i.2.1 * spin i.2.2 * w := by
  have h : skewLimit u v w ≤ min (min (1 + u + v + w) (1 + u - v - w))
      (min (1 - u + v - w) (1 - u - v + w)) := le_rfl
  simp only [le_min_iff] at h
  obtain ⟨i, j, k⟩ := i
  cases i <;> cases j <;> cases k <;> norm_num [spin] <;> linarith

lemma corner_nonneg {u v w : ℝ} (h : 0 ≤ skewLimit u v w) (i : Bool × Bool × Bool) :
    0 ≤ cornerWeight u v w i := by
  have hf := corner_floor u v w i
  unfold cornerWeight corner
  rcases (show spin i.1 * spin i.2.1 * spin i.2.2 = 1 ∨
      spin i.1 * spin i.2.1 * spin i.2.2 = -1 by
    obtain ⟨i, j, k⟩ := i
    cases i <;> cases j <;> cases k <;> norm_num [spin]) with he | he <;> rw [he] <;> linarith

/-! ## B. Moment inversion -/

variable {I : Type} [Fintype I] {p r s t : I → ℝ} {u v w : ℝ}

/-- First and second moments of the three signs, with sign constraints on active labels. -/
structure SignMoments (p r s t : I → ℝ) (u v w : ℝ) : Prop where
  pos : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1
  signs : ∀ i, 0 < p i → r i ^ 2 = 1 ∧ s i ^ 2 = 1 ∧ t i ^ 2 = 1
  meanR : ∑ i, p i * r i = 0
  meanS : ∑ i, p i * s i = 0
  meanT : ∑ i, p i * t i = 0
  pairRS : ∑ i, p i * (r i * s i) = u
  pairRT : ∑ i, p i * (r i * t i) = v
  pairST : ∑ i, p i * (s i * t i) = w

lemma corner_sum (h : SignMoments p r s t u v w) (x y z : ℝ) :
    (∑ i, p i * (1 + x * r i) * (1 + y * s i) * (1 + z * t i)) =
      corner u v w (∑ i, p i * (r i * s i * t i)) x y z := by
  calc
    _ = ∑ i, (p i + x * (p i * r i) + y * (p i * s i) + z * (p i * t i) +
        x * y * (p i * (r i * s i)) + x * z * (p i * (r i * t i)) +
        y * z * (p i * (s i * t i)) + x * y * z * (p i * (r i * s i * t i))) := by
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h.total, h.meanR, h.meanS, h.meanT,
        h.pairRS, h.pairRT, h.pairST, mul_zero, add_zero, corner]

lemma sign_factor {x y : ℝ} (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) :
    0 ≤ 1 + x * y ∧ (1 + x * y ≠ 0 → y = x) := by
  rcases sq_eq_one_iff.mp hx with rfl | rfl <;>
    rcases sq_eq_one_iff.mp hy with rfl | rfl <;> norm_num

lemma sign_corner (h : SignMoments p r s t u v w) {x y z : ℝ}
    (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (hz : z ^ 2 = 1) :
    let m := corner u v w (∑ i, p i * (r i * s i * t i)) x y z
    0 ≤ m ∧ (0 < m → ∃ i, r i = x ∧ s i = y ∧ t i = z) := by
  dsimp only
  rw [← corner_sum h]
  constructor
  · apply Finset.sum_nonneg
    intro i _
    rcases (h.pos i).eq_or_lt with he | hp
    · simp [← he]
    obtain ⟨hr, hs, ht⟩ := h.signs i hp
    exact mul_nonneg (mul_nonneg (mul_nonneg hp.le (sign_factor hx hr).1)
      (sign_factor hy hs).1) (sign_factor hz ht).1
  · intro hp
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp.ne'
    simp only [ne_eq, mul_eq_zero, not_or] at hi
    obtain ⟨hr, hs, ht⟩ := h.signs i ((h.pos i).lt_of_ne (Ne.symm hi.1.1.1))
    exact ⟨i, (sign_factor hx hr).2 hi.1.1.2, (sign_factor hy hs).2 hi.1.2,
      (sign_factor hz ht).2 hi.2⟩

/-! ## C. Support bound -/

lemma spin_square (i : Bool) : spin i ^ 2 = 1 := by cases i <;> norm_num [spin]

lemma skew_bound (h : SignMoments p r s t u v w) :
    |∑ i, p i * (r i * s i * t i)| ≤ skewLimit u v w := by
  have hh (x y z : Bool) := (sign_corner h (spin_square x) (spin_square y) (spin_square z)).1
  simp only [skewLimit, le_min_iff, abs_le]
  have h1 := hh true true true
  have h2 := hh true true false
  have h3 := hh true false true
  have h4 := hh true false false
  have h5 := hh false true true
  have h6 := hh false true false
  have h7 := hh false false true
  have h8 := hh false false false
  simp only [spin, corner, Bool.false_eq_true, ↓reduceIte] at h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

lemma corner_bound (h : SignMoments p r s t u v w) : cornerCount u v w ≤ Fintype.card I := by
  let d := ∑ i, p i * (r i * s i * t i)
  obtain ⟨a, ha, hd⟩ : ∃ a : ℝ, a ^ 2 = 1 ∧ a * d = |d| := by
    rcases le_total 0 d with hp | hn
    · exact ⟨1, by norm_num, by rw [one_mul, abs_of_nonneg hp]⟩
    · exact ⟨-1, by norm_num, by rw [neg_one_mul, abs_of_nonpos hn]⟩
  have hs (i : Bool) : (a * spin i) ^ 2 = 1 := by rw [mul_pow, ha, spin_square, mul_one]
  have hit (j : {i // 0 < cornerWeight u v w i}) :
      ∃ i, r i = a * spin j.val.1 ∧ s i = a * spin j.val.2.1 ∧ t i = a * spin j.val.2.2 := by
    apply (sign_corner h (hs _) (hs _) (hs _)).2
    change 0 < corner u v w d _ _ _
    have he (x y z : ℝ) : corner u v w d (a * x) (a * y) (a * z) =
        corner u v w |d| x y z := by
      rw [← hd]
      unfold corner
      ring_nf
      simp only [show a ^ 3 = a by rw [pow_succ, ha, one_mul], ha]
      ring
    rw [he]
    have hf := corner_floor u v w j.val
    have hb : |d| ≤ skewLimit u v w := skew_bound h
    have hj := j.property
    unfold cornerWeight corner at hj
    unfold corner
    have hp : (spin j.val.1 * spin j.val.2.1 * spin j.val.2.2) ^ 2 = 1 := by
      rw [mul_pow, mul_pow, spin_square, spin_square, spin_square, one_mul, one_mul]
    rcases sq_eq_one_iff.mp hp with he' | he' <;> rw [he'] at hj ⊢ <;> linarith [abs_nonneg d]
  choose f hf using hit
  apply Fintype.card_le_of_injective f
  intro i j hij
  have hn : a ≠ 0 := by intro he; rw [he] at ha; norm_num at ha
  have hi := hf i
  rw [hij, (hf j).1, (hf j).2.1, (hf j).2.2] at hi
  exact Subtype.ext (Prod.ext (spin_injective (mul_left_cancel₀ hn hi.1.symm))
    (Prod.ext (spin_injective (mul_left_cancel₀ hn hi.2.1.symm))
      (spin_injective (mul_left_cancel₀ hn hi.2.2.symm))))

end Steering
