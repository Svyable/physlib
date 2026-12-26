/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.RationalEntropy

/-!
# Exact rational decisions for entropy production

Test a rational proposed constant using integer powers and one rational comparison.

## i. Overview

Integration by parts leaves one logarithm per overlap site. Clearing the
denominators of the rational coefficients turns their linear combination
into a log of a positive rational. This avoids numerical evaluation of logarithms.

## ii. Key results

- `passes_iff` certifies the executable decision for one word.
- `all_levels_iff` characterizes admissibility by an explicit sequence of finite tests.

## iii. Table of contents

- A. Rational log comparisons
- B. Quantum tests

## iv. References

The production pairing is the one in ReversibleFlow.
-/

@[expose] public section
open Finset Real ReversibleFlow ReversibleFlow.Overlap
namespace QuantumRelaxation.Grid

/-! ## A. Rational log comparisons -/

variable {ι : Type*} [Fintype ι]

/-- Least common denominator of a finite coefficient vector. -/
def common (a : ι → ℚ) := univ.lcm fun i => (a i).den

/-- Integer exponent obtained by clearing all denominators. -/
def exponent (a : ι → ℚ) (i : ι) : ℤ := (a i).num * (common a / (a i).den : ℕ)

/-- Product encoding a linear combination of logarithms. -/
def certificate (a x : ι → ℚ) : ℚ := ∏ i, x i ^ exponent a i

private lemma clear_den (a : ι → ℚ) (i : ι) :
    (exponent a i : ℝ) = (common a : ℝ) * (a i : ℝ) := by
  have hd : (a i).den ∣ common a := dvd_lcm (mem_univ i)
  rw [exponent,Int.cast_mul,Int.cast_natCast,Nat.cast_div_charZero hd,Rat.cast_def]
  ring

lemma certificate_iff (a x : ι → ℚ) (hx : ∀ i, 0 < x i) :
    1 ≤ certificate a x ↔ 0 ≤ ∑ i, (a i : ℝ) * log (x i) := by
  have hc : common a ≠ 0 := by simp [common,Finset.lcm_eq_zero_iff]
  have ht : 0 < (common a : ℝ) := by positivity
  have hp (i) : 0 < (x i : ℝ) ^ exponent a i :=
    zpow_pos (by exact_mod_cast hx i) _
  have hl : log (certificate a x : ℝ) =
      (common a : ℝ) * ∑ i, (a i : ℝ) * log (x i) := by
    simp only [certificate,Rat.cast_prod,Rat.cast_zpow]
    rw [log_prod (fun i _ => (hp i).ne'),mul_sum]
    simp only [log_zpow,clear_den,mul_assoc]
  have he : 0 < (certificate a x : ℝ) := by
    simp only [certificate,Rat.cast_prod,Rat.cast_zpow]
    exact prod_pos fun i _ => hp i
  rw [← mul_nonneg_iff_of_pos_left ht,← hl,log_nonneg_iff he]
  norm_cast

/-! ## B. Quantum tests -/

variable [DecidableEq ι]

/-- Rational spectral to stationary density ratio. -/
def densityRatio (q : ι → ℚ) (c : Code ι) (x : ι × ι) := probability c x.2 / q x.1

/-- Coefficients of the log terms in production minus proposed decay. -/
def coefficient (q : ι → ℚ) (r : ι → ι → ℚ) (a : ℚ) (c : Code ι) (x : ι × ι) :=
  -(∑ y : ι × ι, q x.1 * r x.1 y.1 * overlap c x.1 x.2 * overlap c y.1 y.2 *
    (densityRatio q c y - densityRatio q c x)) -
  a * (q x.1 * overlap c x.1 x.2 * densityRatio q c x)

/-- Exact comparison, including equality. -/
def passes (q : ι → ℚ) (r : ι → ι → ℚ) (a : ℚ) (c : Code ι) : Bool :=
  decide (1 ≤ certificate (coefficient q r a c) (densityRatio q c))

/-- All codes of the given height pass. -/
def level (q : ι → ℚ) (r : ι → ι → ℚ) (a : ℚ) (n : ℕ) :=
  decide (∀ c ∈ tests ι n, passes q r a c = true)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : OrthonormalBasis ι ℂ H) [Nonempty ι]

lemma passes_iff (q : ι → ℚ) (r : ι → ι → ℚ) (a : ℚ) (c : Code ι)
    (hq : ∀ i, 0 < q i) (hb : ∀ i j, q i * r i j = q j * r j i) :
    passes q r a c = true ↔
      (a : ℝ) * relative e (state e c) (fun i => q i) ≤
        dissipation e (state e c) (fun i => q i) (fun i j => r i j) := by
  let Q := fun i => (q i : ℝ)
  let R := fun i j => (r i j : ℝ)
  let ρ := state e c
  have hq' (i) : 0 < Q i := by unfold Q; exact_mod_cast hq i
  have hb' (i j) : Q i * R i j = Q j * R j i := by unfold Q R; exact_mod_cast hb i j
  have he (x) : (densityRatio q c x : ℝ) = ratio ρ Q x := by
    rw [densityRatio,Rat.cast_div,probability_correct e]
    rfl
  have hp (x) : 0 < densityRatio q c x := by
    have h : 0 < (densityRatio q c x : ℝ) := by
      rw [he]
      exact div_pos (state_pos e c _) (hq' _)
    exact_mod_cast h
  have hk (x) : (coefficient q r a c x : ℝ) =
      -flux e ρ Q R x - a * (mass Q (weights e ρ) x * ratio ρ Q x) := by
    simp only [coefficient,Rat.cast_sub,Rat.cast_neg,Rat.cast_sum,Rat.cast_mul,he,
      overlap_correct e]
    rfl
  rw [passes,decide_eq_true_eq,certificate_iff _ _ hp]
  conv_rhs => rw [← sub_nonneg]
  change _ ↔ 0 ≤ dissipation e ρ Q R - a * relative e ρ Q
  rw [relative_lift e ρ hq' (state_pos e c)]
  unfold dissipation conductance
  rw [← neg_neg (production _ _ _),← pairing _ (symmetry hb' (weights e ρ)),
    ← sum_neg_distrib,mul_sum,← sum_sub_distrib]
  apply iff_of_eq
  apply congrArg (fun z : ℝ => 0 ≤ z)
  refine sum_congr rfl fun x _ => ?_
  rw [hk,he,sub_mul,neg_mul,mul_assoc]
  rfl

lemma all_levels_iff (q : ι → ℚ) (r : ι → ι → ℚ) (a : ℚ)
    (hq : ∀ i, 0 < q i) (hb : ∀ i j, q i * r i j = q j * r j i) :
    (∀ n, level q r a n = true) ↔
      Admissible e (fun i => q i) (fun i j => r i j) a := by
  rw [complete_tests e (fun i => by exact_mod_cast hq i)]
  simp only [level,decide_eq_true_eq,passes_iff e q r a _ hq hb]

end QuantumRelaxation.Grid
