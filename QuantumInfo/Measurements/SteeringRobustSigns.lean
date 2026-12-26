/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringCorners

/-!
# Robust counting of response signs

Near extremality forces seven distinct response patterns even for stochastic reports.

## i. Overview

Assign each label to the signs of its biases. A corner missed by this assignment
has small probability under independent randomization, controlled by the sum of
the three bias defects. Moment inversion around pair correlations of minus one
quarter forces seven corners above that bound.

## ii. Key results

- `Steering.missed_corner` bounds the mass of a missing sign pattern.
- `Steering.robust_count` gives a quantitative obstruction to six labels.

## iii. Table of contents

- A. Bias defects
- B. Corner mass
- C. Counting sign patterns
- D. Error estimates

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

variable {I : Type} [Fintype I] {p r s t L : I → ℝ}

/-! ## A. Bias defects -/

/-- A sign of a bias counts only when the product is strictly positive. -/
def Hits (x y z a b c : ℝ) : Prop := 0 < x * a ∧ 0 < y * b ∧ 0 < z * c

lemma bias_factor {x a : ℝ} (hx : x ^ 2 = 1) (ha : a ^ 2 ≤ 1) :
    0 ≤ 1 + x * a ∧ 1 + x * a ≤ 2 ∧ (x * a ≤ 0 → 1 + x * a ≤ 1 - a ^ 2) := by
  have he : (x * a) ^ 2 = a ^ 2 := by rw [mul_pow, hx, one_mul]
  have hl : -1 ≤ x * a := by linarith [sq_nonneg (x * a + 1)]
  refine ⟨by linarith, by linarith [sq_nonneg (x * a - 1)], fun h => ?_⟩
  linarith [mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ x * a + 1 by linarith)]

lemma missed_corner {x y z a b c l : ℝ} (hx : x ^ 2 = 1) (hy : y ^ 2 = 1)
    (hz : z ^ 2 = 1) (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1) (hc : c ^ 2 ≤ 1)
    (hr : 1 - a ^ 2 ≤ l) (hs : 1 - b ^ 2 ≤ l) (ht : 1 - c ^ 2 ≤ l)
    (hm : ¬ Hits x y z a b c) :
    (1 + x * a) * (1 + y * b) * (1 + z * c) ≤ 4 * l := by
  obtain ⟨a0, a2, ax⟩ := bias_factor hx ha
  obtain ⟨b0, b2, by'⟩ := bias_factor hy hb
  obtain ⟨c0, c2, cz⟩ := bias_factor hz hc
  have hl : 0 ≤ l := by linarith
  by_cases h1 : 0 < x * a
  · by_cases h2 : 0 < y * b
    · have h3 := (cz (le_of_not_gt fun h => hm ⟨h1, h2, h⟩)).trans ht
      calc
        _ ≤ 2 * 2 * l := by gcongr
        _ = _ := by ring
    · have h3 := (by' (le_of_not_gt h2)).trans hs
      calc
        _ ≤ 2 * l * 2 := by gcongr
        _ = _ := by ring
  · have h3 := (ax (le_of_not_gt h1)).trans hr
    calc
      _ ≤ l * 2 * 2 := by gcongr
      _ = _ := by ring

/-! ## B. Corner mass -/

/-- Weighted pair correlation of two stochastic biases. -/
def pairMean (p r s : I → ℝ) : ℝ := ∑ i, p i * (r i * s i)

/-- Normalization, unbiasedness and per-label bounds without a small-noise hypothesis. -/
structure SignLaw (p r s t L : I → ℝ) : Prop where
  pos : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1
  meanR : ∑ i, p i * r i = 0
  meanS : ∑ i, p i * s i = 0
  meanT : ∑ i, p i * t i = 0
  bounds : ∀ i, r i ^ 2 ≤ 1 ∧ s i ^ 2 ≤ 1 ∧ t i ^ 2 ≤ 1
  defects : ∀ i, 1 - r i ^ 2 ≤ L i ∧ 1 - s i ^ 2 ≤ L i ∧ 1 - t i ^ 2 ≤ L i

/-- Quantitative moment assumptions for a label count, allowing arbitrary stochastic biases. -/
structure NearSigns (p r s t L : I → ℝ) : Prop where
  pos : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1
  meanR : ∑ i, p i * r i = 0
  meanS : ∑ i, p i * s i = 0
  meanT : ∑ i, p i * t i = 0
  bounds : ∀ i, r i ^ 2 ≤ 1 ∧ s i ^ 2 ≤ 1 ∧ t i ^ 2 ≤ 1
  defects : ∀ i, 1 - r i ^ 2 ≤ L i ∧ 1 - s i ^ 2 ≤ L i ∧ 1 - t i ^ 2 ≤ L i
  small : ∑ i, p i * L i ≤ 1 / 50
  rs : pairMean p r s ∈ Set.Icc (-3/10 : ℝ) (-1/5)
  rt : pairMean p r t ∈ Set.Icc (-3/10 : ℝ) (-1/5)
  st : pairMean p s t ∈ Set.Icc (-3/10 : ℝ) (-1/5)

/-- Forget the specialized numerical tolerances. -/
lemma NearSigns.law (h : NearSigns p r s t L) : SignLaw p r s t L :=
  ⟨h.pos, h.total, h.meanR, h.meanS, h.meanT, h.bounds, h.defects⟩

lemma sign_mass (h : SignLaw p r s t L) (x y z : ℝ) :
    (∑ i, p i * ((1 + x * r i) * (1 + y * s i) * (1 + z * t i))) =
      corner (pairMean p r s) (pairMean p r t) (pairMean p s t)
        (∑ i, p i * (r i * s i * t i)) x y z := by
  calc
    _ = ∑ i, (p i + x * (p i * r i) + y * (p i * s i) + z * (p i * t i) +
        x * y * (p i * (r i * s i)) + x * z * (p i * (r i * t i)) +
        y * z * (p i * (s i * t i)) + x * y * z * (p i * (r i * s i * t i))) := by
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h.total, h.meanR, h.meanS, h.meanT,
        mul_zero, add_zero, corner, pairMean]

lemma near_mass (h : NearSigns p r s t L) (x y z : ℝ) :
    (∑ i, p i * ((1 + x * r i) * (1 + y * s i) * (1 + z * t i))) =
      corner (pairMean p r s) (pairMean p r t) (pairMean p s t)
        (∑ i, p i * (r i * s i * t i)) x y z :=
  sign_mass h.law x y z

lemma defect_hit (h : SignLaw p r s t L) {x y z : ℝ}
    (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (hz : z ^ 2 = 1) :
    let m := corner (pairMean p r s) (pairMean p r t) (pairMean p s t)
      (∑ i, p i * (r i * s i * t i)) x y z
    0 ≤ m ∧ (4 * (∑ i, p i * L i) < m → ∃ i, Hits x y z (r i) (s i) (t i)) := by
  dsimp only
  rw [← sign_mass h]
  constructor
  · refine Finset.sum_nonneg fun i _ => mul_nonneg (h.pos i) ?_
    obtain ⟨hr, hs, ht⟩ := h.bounds i
    exact mul_nonneg (mul_nonneg (bias_factor hx hr).1 (bias_factor hy hs).1)
      (bias_factor hz ht).1
  · intro hm
    by_contra! hn
    have hu : (∑ i, p i * ((1 + x * r i) * (1 + y * s i) * (1 + z * t i))) ≤
        4 * ∑ i, p i * L i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      obtain ⟨hr, hs, ht⟩ := h.bounds i
      obtain ⟨dr, ds, dt⟩ := h.defects i
      rw [mul_left_comm (4 : ℝ)]
      exact mul_le_mul_of_nonneg_left (missed_corner hx hy hz hr hs ht dr ds dt (hn i)) (h.pos i)
    exact hm.not_ge hu

lemma near_hit (h : NearSigns p r s t L) {x y z : ℝ}
    (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (hz : z ^ 2 = 1) :
    let m := corner (pairMean p r s) (pairMean p r t) (pairMean p s t)
      (∑ i, p i * (r i * s i * t i)) x y z
    0 ≤ m ∧ (1 / 10 ≤ m → ∃ i, Hits x y z (r i) (s i) (t i)) := by
  have he := defect_hit h.law hx hy hz
  exact ⟨he.1, fun hm => he.2 (by linarith [h.small])⟩

/-! ## C. Counting sign patterns -/

lemma orient_mass {u v w d : ℝ} (hu : u ∈ Set.Icc (-3/10 : ℝ) (-1/5))
    (hv : v ∈ Set.Icc (-3/10 : ℝ) (-1/5)) (hw : w ∈ Set.Icc (-3/10 : ℝ) (-1/5))
    (hp : 0 ≤ corner u v w d 1 1 1) (hm : 0 ≤ corner u v w d (-1) (-1) (-1)) :
    ∃ a : ℝ, a ^ 2 = 1 ∧ ∀ i j k : Bool, (i, j, k) ≠ (false, false, false) →
      1 / 10 ≤ corner u v w d (a * spin i) (a * spin j) (a * spin k) := by
  obtain ⟨hu1, hu2⟩ := hu
  obtain ⟨hv1, hv2⟩ := hv
  obtain ⟨hw1, hw2⟩ := hw
  unfold corner at hp hm
  rcases le_total 0 d with hd | hd
  · refine ⟨1, by norm_num, ?_⟩
    intro i j k h
    cases i <;> cases j <;> cases k <;>
      first | exact (h rfl).elim | (norm_num [corner, spin]; linarith)
  · refine ⟨-1, by norm_num, ?_⟩
    intro i j k h
    cases i <;> cases j <;> cases k <;>
      first | exact (h rfl).elim | (norm_num [corner, spin]; linarith)

lemma same_spin {i j : Bool} {a b : ℝ} (hi : 0 < a * spin i * b)
    (hj : 0 < a * spin j * b) : i = j := by
  cases i <;> cases j <;> norm_num [spin] at hi hj ⊢ <;> linarith

lemma robust_count (h : NearSigns p r s t L) : 7 ≤ Fintype.card I := by
  have h1 : (1 : ℝ) ^ 2 = 1 := by norm_num
  have h2 : (-1 : ℝ) ^ 2 = 1 := by norm_num
  obtain ⟨a, ha, ho⟩ := orient_mass h.rs h.rt h.st
    (near_hit h h1 h1 h1).1 (near_hit h h2 h2 h2).1
  let J := {j : Bool × Bool × Bool // j ≠ (false, false, false)}
  have he (i : Bool) : (a * spin i) ^ 2 = 1 := by rw [mul_pow, ha, spin_square, one_mul]
  have hit (j : J) : ∃ i, Hits (a * spin j.val.1) (a * spin j.val.2.1) (a * spin j.val.2.2)
      (r i) (s i) (t i) :=
    (near_hit h (he _) (he _) (he _)).2 (ho _ _ _ j.property)
  choose f hf using hit
  have hj : Fintype.card J = 7 := by simp [J]
  rw [← hj]
  apply Fintype.card_le_of_injective f
  intro i j hij
  have hi := hf i
  rw [hij] at hi
  exact Subtype.ext (Prod.ext (same_spin hi.1 (hf j).1)
    (Prod.ext (same_spin hi.2.1 (hf j).2.1) (same_spin hi.2.2 (hf j).2.2)))

/-! ## D. Error estimates -/

/-- Scaled deficit in the steering witness for direction `(2/3, 2/3, 1/3)`.
The inputs `x,y,z` are expectations divided by the corresponding component. -/
def signLoss (r s t x y z : ℝ) : ℝ := 18 - 8 * (r * x) - 8 * (s * y) - 2 * (t * z)

lemma loss_bounds {r s t x y z : ℝ} (hr : r ^ 2 ≤ 1) (hs : s ^ 2 ≤ 1) (ht : t ^ 2 ≤ 1)
    (he : 4 * x ^ 2 + 4 * y ^ 2 + z ^ 2 ≤ 9) :
    let l := signLoss r s t x y z
    (1 - r ^ 2 ≤ l ∧ 1 - s ^ 2 ≤ l ∧ 1 - t ^ 2 ≤ l) ∧
      (s - y) ^ 2 ≤ l ∧ (t - z) ^ 2 ≤ l := by
  dsimp only [signLoss]
  have hx := sq_nonneg (r - x)
  have hy := sq_nonneg (s - y)
  have hz := sq_nonneg (t - z)
  exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith, by linarith⟩

lemma close_pair {y : I → ℝ} {v : ℝ} (hv : v ∈ Set.Icc (9999/10000 : ℝ) 1)
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (hl : ∑ i, p i * L i = 18 * (1 - v)) (hr : ∀ i, r i ^ 2 ≤ 1)
    (hy : ∀ i, (s i - y i) ^ 2 ≤ L i) (he : pairMean p r y = -v / 4) :
    pairMean p r s ∈ Set.Icc (-3/10 : ℝ) (-1/5) := by
  have hh (i : I) :
      |r i * s i - r i * y i| ≤ 10 * L i + 1/40 := by
    rw [abs_le]
    constructor <;> linarith [hr i, hy i, sq_nonneg (s i - y i - r i / 20),
      sq_nonneg (s i - y i + r i / 20)]
  have hb : |pairMean p r s - pairMean p r y| ≤ 10 * (18 * (1 - v)) + 1/40 := by
    unfold pairMean
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, p i * (10 * L i + 1/40) := by
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (hp i)]
        exact mul_le_mul_of_nonneg_left (hh i) (hp i)
      _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hn, one_mul]
        rw [← hl, Finset.mul_sum]
        exact congrArg (fun z : ℝ => z + 1/40) (Finset.sum_congr rfl fun i _ => by ring)
  rw [he, abs_le] at hb
  constructor <;> linarith [hv.1, hv.2, hb.1, hb.2]

end Steering
