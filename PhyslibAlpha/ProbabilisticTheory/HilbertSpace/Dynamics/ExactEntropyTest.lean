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
- `upper_converges` proves convergence of an executable sequence of strict upper bounds.

## iii. Table of contents

- A. Rational log comparisons
- B. Quantum tests
- C. Rational upper bounds

## iv. References

The production pairing is the one in ReversibleFlow.
-/

@[expose] public section
open Filter Finset Real ReversibleFlow ReversibleFlow.Overlap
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

/-! ## C. Rational upper bounds -/

/-- Rational coefficients refuted by at least one test up through level n. -/
def rejected (q : ι → ℚ) (r : ι → ι → ℚ) (n : ℕ) :=
  (alphabet n).filter fun a => ((List.range (n+1)).any fun k => !level q r a k) = true

omit [Nonempty ι] in
private lemma mem_rejected {q : ι → ℚ} {r : ι → ι → ℚ} {n : ℕ} {a : ℚ} :
    a ∈ rejected q r n ↔ a ∈ alphabet n ∧ ∃ k < n+1, level q r a k = false := by
  simp [rejected,List.any_eq_true]

/-- A certified strict upper bound, or none until the first refutation. -/
def upper (q : ι → ℚ) (r : ι → ι → ℚ) (n : ℕ) : Option ℚ :=
  if h : (rejected q r n).Nonempty then some ((rejected q r n).min' h) else none

omit [Nonempty ι] in
lemma refutation_iff [Nontrivial ι] (q : ι → ℚ) (r : ι → ι → ℚ)
    (hq : ∀ i, 0 < q i) (hn : ∑ i, q i = 1)
    (hr : ∀ i j, 0 ≤ r i j) (hb : ∀ i j, q i * r i j = q j * r j i) (a : ℚ) :
    (∃ n, level q r a n = false) ↔
      optimum e (fun i => q i) (fun i j => r i j) < a := by
  have hp (i) : 0 < (q i : ℝ) := by exact_mod_cast hq i
  have hs : ∑ i, (q i : ℝ) = 1 := by exact_mod_cast hn
  have ht (i j) : 0 ≤ (r i j : ℝ) := by exact_mod_cast hr i j
  have h := sharp_constant e hp hs ht
  rw [← not_le,← not_iff_not]
  simp only [not_exists,Bool.not_eq_false,not_not,all_levels_iff e q r a hq hb]
  refine ⟨fun ha => h.2 ha,fun ha τ hτ => ?_⟩
  have hd : 0 ≤ relative e τ (fun i => q i) :=
    sub_nonneg.mpr (tangent τ ⟨e,_,fun i => (hp i).le,hs⟩ hp)
  exact (mul_le_mul_of_nonneg_right ha hd).trans (h.1 τ hτ)

omit [Nonempty ι] in
/-- Whenever a stage returns a number, that number strictly exceeds the optimum. -/
lemma upper_sound [Nontrivial ι] (q : ι → ℚ) (r : ι → ι → ℚ)
    (hq : ∀ i, 0 < q i) (hn : ∑ i, q i = 1)
    (hr : ∀ i j, 0 ≤ r i j) (hb : ∀ i j, q i * r i j = q j * r j i)
    {n : ℕ} {a : ℚ} (hs : upper q r n = some a) :
    optimum e (fun i => q i) (fun i j => r i j) < a := by
  unfold upper at hs
  split at hs
  · rename_i h
    obtain ⟨k,_,hk⟩ := (mem_rejected.mp (min'_mem (rejected q r n) h)).2
    rw [← Option.some.inj hs]
    exact (refutation_iff e q r hq hn hr hb _).mp ⟨k,hk⟩
  contradiction

omit [Nonempty ι] in
/-- At every sufficiently high stage the computer returns an upper bound strictly
within ε of the optimal constant. This is one-sided convergence. -/
lemma upper_converges [Nontrivial ι] (q : ι → ℚ) (r : ι → ι → ℚ)
    (hq : ∀ i, 0 < q i) (hn : ∑ i, q i = 1)
    (hr : ∀ i j, 0 ≤ r i j) (hb : ∀ i j, q i * r i j = q j * r j i) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, ∃ a : ℚ, upper q r n = some a ∧
      optimum e (fun i => q i) (fun i j => r i j) < a ∧
      (a : ℝ) < optimum e (fun i => q i) (fun i j => r i j) + ε := by
  let A := optimum e (fun i => q i) (fun i j => r i j)
  obtain ⟨b,hl,hu⟩ := exists_rat_btwn (lt_add_of_pos_right A hε)
  obtain ⟨k,hk⟩ := (refutation_iff e q r hq hn hr hb b).mpr hl
  filter_upwards [alphabet_exhausts b,Filter.eventually_ge_atTop k] with n hbn hkn
  have hm : b ∈ rejected q r n :=
    mem_rejected.mpr ⟨hbn,k,Nat.lt_succ_of_le hkn,hk⟩
  have he : (rejected q r n).Nonempty := ⟨b,hm⟩
  let a := (rejected q r n).min' he
  refine ⟨a,by simp [upper,he,a],?_,?_⟩
  · exact upper_sound e q r hq hn hr hb (n := n) (by simp [upper,he,a])
  · have hab : a ≤ b := min'_le _ _ hm
    exact lt_of_le_of_lt (by exact_mod_cast hab : (a : ℝ) ≤ b) hu

end QuantumRelaxation.Grid
