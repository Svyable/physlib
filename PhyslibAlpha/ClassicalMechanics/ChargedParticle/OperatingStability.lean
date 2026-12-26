/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.IgnitionThreshold
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Stability of the plasma heater cycle

The ignition threshold separates finite shutdown from convergence to sustained operation.

## i. Overview

With a strict surplus at saturation and thermal return between zero and one
(excluding one), every drive above ignition enters the saturated branch in finite
time. Thereafter the signed error is multiplied by the thermal gain on each cycle.
The upper operating point is locally asymptotically stable. A drive below ignition
reaches zero in finitely many cycles. At the exact critical load the two positive
points coincide, so contraction from above coexists with extinction from below.

These claims concern iteration of a scalar electrical model at fixed fuel response,
fixed voltage layout and constant demand. They do not establish stability of the
plasma against spatial perturbations.

## ii. Key results

- `saturated_error` gives an exact rate for every iterate in the upper region.
- `operating_stable` proves local stability and convergence.
- `above_ignition` extends convergence to every drive above the ignition threshold.
- `below_ignition` and `overload_shutdown` give finite extinction.

## iii. Table of contents

- A. Saturated operation
- B. The attraction basin
- C. Extinction

## iv. References

* The electrical return map is defined in `SpaceCharge`.
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.DirectConverter

open Filter Topology

variable {a b S L x : ℝ}

/-!

## A. Saturated operation

-/

/-- Once saturated, the plant stays saturated whenever it covers its load there. -/
lemma saturated_step (ha : 0 ≤ a) (hS : 0 < S) (h : L ≤ (a + b - 1) * S) (hx : S ≤ x) :
    S ≤ heaterStep a b S L x ∧ heaterStep a b S L x = a * x + b * S - L := by
  have he : S ≤ a * x + b * S - L := by linarith [mul_le_mul_of_nonneg_left hx ha]
  rw [heaterStep, min_eq_right hx, max_eq_right (hS.le.trans he)]
  exact ⟨he, rfl⟩

lemma saturated_iterate (ha : 0 ≤ a) (hS : 0 < S) (h : L ≤ (a + b - 1) * S) (hx : S ≤ x)
    (n : ℕ) : S ≤ (heaterStep a b S L)^[n] x := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (saturated_step ha hS h ih).1

/-- The signed error contracts geometrically with the exact factor a. -/
lemma saturated_error (ha : 0 ≤ a) (ha1 : a < 1) (hS : 0 < S)
    (h : L ≤ (a + b - 1) * S) (hx : S ≤ x) (n : ℕ) :
    (heaterStep a b S L)^[n] x - operating a b S L = a ^ n * (x - operating a b S L) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hf := (saturated_step ha hS h (operating_ge ha1 h)).2
    rw [(operating_running ha1 hS h).2] at hf
    rw [Function.iterate_succ_apply', (saturated_step ha hS h (saturated_iterate ha hS h hx n)).2,
      pow_succ', mul_assoc, ← ih]
    linarith

lemma saturated_tendsto (ha : 0 ≤ a) (ha1 : a < 1) (hS : 0 < S)
    (h : L ≤ (a + b - 1) * S) (hx : S ≤ x) :
    Tendsto (fun n : ℕ => (heaterStep a b S L)^[n] x) atTop (𝓝 (operating a b S L)) := by
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one ha ha1).mul_const
    (x - operating a b S L)).add_const (operating a b S L)
  rw [zero_mul, zero_add] at ht
  exact ht.congr fun n => (sub_eq_iff_eq_add.mp (saturated_error ha ha1 hS h hx n)).symm

/-- Local asymptotic stability, with a neighborhood chosen inside the saturated region. -/
lemma operating_stable (ha : 0 ≤ a) (ha1 : a < 1) (hS : 0 < S)
    (h : L < (a + b - 1) * S) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℝ, |y - operating a b S L| < δ →
      (∀ n : ℕ, |(heaterStep a b S L)^[n] y - operating a b S L| < ε) ∧
      Tendsto (fun n : ℕ => (heaterStep a b S L)^[n] y) atTop (𝓝 (operating a b S L)) := by
  have ho : S < operating a b S L := (lt_div_iff₀ (sub_pos.mpr ha1)).mpr (by linarith)
  refine ⟨min ε (operating a b S L - S), lt_min hε (sub_pos.mpr ho), ?_⟩
  intro y hy
  obtain ⟨he, hd⟩ := lt_min_iff.mp hy
  have hs : S ≤ y := by linarith [(abs_lt.mp hd).1]
  refine ⟨fun n => ?_, saturated_tendsto ha ha1 hS h.le hs⟩
  rw [saturated_error ha ha1 hS h.le hs, abs_mul, abs_of_nonneg (pow_nonneg ha n)]
  have hpow : a ^ n ≤ 1 := pow_le_one₀ ha ha1.le
  exact ((mul_le_mul_of_nonneg_right hpow (abs_nonneg _)).trans_eq (one_mul _)).trans_lt he

/-!

## B. The attraction basin

-/

/-- The distance above ignition grows until the current limit is reached. -/
lemma reaches_saturation (hS : 0 < S) (hL : 0 < L) (h : L ≤ (a + b - 1) * S)
    (hx : ignition a b L < x) : ∃ n : ℕ, S ≤ (heaterStep a b S L)^[n] x := by
  have hg := excess_gain hS hL h
  let d := x * (a + b - 1) - L
  have hd : 0 < d := sub_pos.mpr ((div_lt_iff₀ hg).mp hx)
  by_contra! hn
  have bound (n : ℕ) : x + n * d ≤ (heaterStep a b S L)^[n] x := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hi : x ≤ (heaterStep a b S L)^[n] x :=
        le_trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hd.le)) ih
      have hmul := mul_le_mul_of_nonneg_right hi hg.le
      rw [Function.iterate_succ_apply', heaterStep, min_eq_left (hn n).le, Nat.cast_succ]
      apply le_max_of_le_right
      unfold d at *
      linarith
  obtain ⟨n, hn'⟩ := exists_nat_gt ((S - x) / d)
  linarith [(div_lt_iff₀ hd).mp hn', bound n, hn n]

/-- Any initial drive above ignition converges to the high operating point. -/
lemma above_ignition (ha : 0 ≤ a) (ha1 : a < 1) (hS : 0 < S) (hL : 0 < L)
    (h : L ≤ (a + b - 1) * S) (hx : ignition a b L < x) :
    Tendsto (fun n : ℕ => (heaterStep a b S L)^[n] x) atTop (𝓝 (operating a b S L)) := by
  obtain ⟨m, hm⟩ := reaches_saturation hS hL h hx
  apply (tendsto_add_atTop_iff_nat m).mp
  simpa only [Function.iterate_add_apply] using saturated_tendsto ha ha1 hS h hm

/-!

## C. Extinction

-/

/-- A uniform positive shortfall on the path to shutdown forces finite extinction. -/
lemma finite_shutdown (hx : 0 ≤ x) {d : ℝ} (hd : 0 < d)
    (hl : ∀ y : ℝ, 0 ≤ y → y ≤ x → a * y + b * min y S - L ≤ y - d) :
    ∃ n : ℕ, (heaterStep a b S L)^[n] x = 0 := by
  by_contra! hn
  have bound (n : ℕ) :
      0 ≤ (heaterStep a b S L)^[n] x ∧ (heaterStep a b S L)^[n] x ≤ x - n * d := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      have ht := hl _ ih.1 (ih.2.trans (sub_le_self _ (mul_nonneg (Nat.cast_nonneg n) hd.le)))
      have hp := hn (n + 1)
      rw [Function.iterate_succ_apply', heaterStep] at hp ⊢
      have hnz := (lt_of_le_of_ne (le_max_left _ _) hp.symm)
      refine ⟨hnz.le, ?_⟩
      rw [max_eq_right ((lt_max_iff.mp hnz).resolve_left (lt_irrefl _)).le, Nat.cast_succ]
      linarith [ih.2]
  obtain ⟨n, hn'⟩ := exists_nat_gt (x / d)
  linarith [(div_lt_iff₀ hd).mp hn', (bound n).1, (bound n).2]

/-- Even at the critical load, every strictly subignition drive dies in finite time. -/
lemma below_ignition (hS : 0 < S) (hL : 0 < L) (h : L ≤ (a + b - 1) * S)
    (hx : 0 ≤ x) (hi : x < ignition a b L) :
    ∃ n : ℕ, (heaterStep a b S L)^[n] x = 0 := by
  have hg := excess_gain hS hL h
  have hs : ignition a b L ≤ S := (div_le_iff₀ hg).mpr (by rwa [mul_comm])
  apply finite_shutdown hx (sub_pos.mpr ((lt_div_iff₀ hg).mp hi))
  intro y _ hy
  rw [min_eq_left (hy.trans (hi.le.trans hs))]
  linarith [mul_le_mul_of_nonneg_right hy hg.le]

/-- When the balance fails at saturation, even arbitrarily large initial drives
reach shutdown in finitely many cycles. -/
lemma overload_shutdown (ha1 : a < 1) (hL : 0 < L) (h : (a + b - 1) * S < L)
    (hx : 0 ≤ x) : ∃ n : ℕ, (heaterStep a b S L)^[n] x = 0 := by
  apply finite_shutdown hx (lt_min hL (sub_pos.mpr h))
  intro y hy _
  rcases le_total y S with hs | hs
  · rw [min_eq_left hs]
    rcases le_total 0 (a + b - 1) with hg | hg
    · linarith [mul_le_mul_of_nonneg_left hs hg, min_le_right L (L - (a + b - 1) * S)]
    · linarith [mul_nonpos_of_nonpos_of_nonneg hg hy, min_le_left L (L - (a + b - 1) * S)]
  · rw [min_eq_right hs]
    linarith [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr ha1.le),
      min_le_right L (L - (a + b - 1) * S)]

end ClassicalMechanics.DirectConverter
