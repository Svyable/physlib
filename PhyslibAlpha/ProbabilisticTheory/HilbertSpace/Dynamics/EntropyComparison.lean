/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.EntropyCut

/-!
# Lower bounds by comparison with a balanced cut

A pointwise comparison of off-diagonal rates suffices for population entropy decay.

## i. Overview

The comparison chain uses destination weight once across the cut and three times
within either side. Jensen's inequality compresses its entropy production to
a binary estimate, even for unequal numbers of sites and nonuniform weights.

## ii. Key results

- `population_lower` only needs off-diagonal rate comparisons.
- `cut_lower` uses total intensity to transfer the estimate to the quantum system.
- `cut_exact` permits arbitrary additional reversible jumps inside either side.

## iii. Table of contents

- A. Conditional logarithms
- B. Comparison
- C. Sharpness

## iv. References

Uses the binary entropy estimate and the decomposition of quantum production.
-/

@[expose] public section
noncomputable section
open Finset Real ReversibleFlow
namespace QuantumRelaxation.Cut
open Qubit

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {q x : ι → ℝ} {r : ι → ι → ℝ} {m g a : ℝ} {s : ι → Bool}

/-! ## A. Conditional logarithms -/

/-- Mass on the specified side for a density ratio x. -/
def total (q x : ι → ℝ) (s : ι → Bool) (b : Bool) :=
  ∑ i ∈ side s b, q i * x i

private lemma total_pos (hq : ∀ i, 0 < q i) (hs : Balanced q s)
    (hx : ∀ i, 0 < x i) (b : Bool) : 0 < total q x s b := by
  have hn : (side s b).Nonempty := by
    by_contra! hh
    have := hs b
    simp [hh] at this
  exact sum_pos (fun i _ => mul_pos (hq i) (hx i)) hn

private lemma conditional_log (hq : ∀ i, 0 < q i) (hs : Balanced q s)
    (hx : ∀ i, 0 < x i) (b : Bool) :
    ∑ i ∈ side s b, q i * log (x i) ≤ (1/2) * log (2 * total q x s b) := by
  let M := 2 * total q x s b
  have hm : 0 < M := mul_pos two_pos (total_pos hq hs hx b)
  have he (i) : q i * (log (x i) - log M) ≤ q i * x i / M - q i := by
    have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (hx i) hm)) (hq i).le
    rwa [log_div (hx i).ne' hm.ne',mul_sub (q i) (_ / _),← mul_div_assoc,mul_one] at h
  have hl := sum_le_sum (s := side s b) fun i _ => he i
  simp only [mul_sub,sum_sub_distrib,← sum_mul,← sum_div,hs b] at hl
  have hh : (∑ i ∈ side s b, q i * x i) / M = 1 / 2 := by
    rw [div_eq_iff hm.ne']
    change total q x s b = 1/2 * (2 * total q x s b)
    ring
  rw [hh] at hl
  exact sub_nonpos.mp (hl.trans (sub_self _).le)

private lemma binary_log {P Q : ℝ} (hp : 0 < P) (hq : 0 < Q) (ht : P + Q = 1) :
    (1 + 2*P) * (1/2 * log (2*P)) + (1 + 2*Q) * (1/2 * log (2*Q)) ≤ 0 := by
  let u := P - Q
  have hu : 1 + u = 2*P := by unfold u; linarith
  have hv : 1 - u = 2*Q := by unfold u; linarith
  by_cases hz : u = 0
  · rw [← hu,← hv,hz]
    simp
  have hh := (tilted (by linarith : -1 < u) (by linarith) hz).2
  rw [binary,odds,hu,hv] at hh
  unfold u at hh
  linarith [congrArg (fun y => y * log (2*P)) ht,congrArg (fun y => y * log (2*Q)) ht]

private lemma log_sum (hq : ∀ i, 0 < q i) (hs : Balanced q s)
    (hx : ∀ i, 0 < x i) (hn : ∑ i, q i * x i = 1) :
    ∑ i, q i * (1 + 2 * total q x s (s i)) * log (x i) ≤ 0 := by
  have he (b) : ∑ i ∈ side s b, q i * (1 + 2 * total q x s (s i)) * log (x i) ≤
      (1 + 2 * total q x s b) * (1/2 * log (2 * total q x s b)) := by
    have hp := total_pos hq hs hx b
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (conditional_log hq hs hx b)
      (by positivity : 0 ≤ 1 + 2 * total q x s b))
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [on_side b hi]
    ring
  rw [← sides_add s]
  exact (add_le_add (he true) (he false)).trans (binary_log (total_pos hq hs hx true)
    (total_pos hq hs hx false) ((sides_add s _).trans hn))

/-! ## B. Comparison -/

/-- The comparison kernel in units of stationary mass. -/
def multiplier (s : ι → Bool) (i j : ι) : ℝ := if s i = s j then 3 else 1

private lemma row_sum (s : ι → Bool) (f : ι → ℝ) (i : ι) :
    ∑ j, multiplier s i j * f j = ∑ j, f j + 2 * ∑ j ∈ side s (s i), f j := by
  rw [side,sum_filter,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold multiplier
  split <;> simp [*,eq_comm]; ring

private lemma comparison_flux (hs : Balanced q s) (hq : ∑ i, q i = 1)
    (hn : ∑ i, q i * x i = 1) (i : ι) :
    inflow (fun i j => q i * q j * multiplier s i j) x i =
      q i * (1 + 2 * total q x s (s i)) - 2 * (q i * x i) := by
  have he : inflow (fun i j => q i * q j * multiplier s i j) x i =
      q i * (∑ j, multiplier s i j * (q j * x j)) -
      q i * (∑ j, multiplier s i j * q j) * x i := by
    rw [inflow,mul_sum,mul_sum,sum_mul,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he,row_sum s (fun j => q j * x j),row_sum s q,hn,hq,hs]
  unfold total
  ring

private lemma comparison_bound (hq : ∀ i, 0 < q i) (hq1 : ∑ i, q i = 1)
    (hs : Balanced q s) (hx : ∀ i, 0 < x i) (hn : ∑ i, q i * x i = 1) :
    2 * (∑ i, q i * x i * log (x i)) ≤
      production (fun i j => q i * q j * multiplier s i j) x (fun i => log (x i)) := by
  have hb (i j) : q i * q j * multiplier s i j = q j * q i * multiplier s j i := by
    rw [mul_comm (q i)]
    simp [multiplier,eq_comm]
  rw [← neg_le_neg_iff,← pairing _ hb]
  simp only [comparison_flux hs hq1 hn,sub_mul,sum_sub_distrib]
  have he : (∑ i, 2 * (q i * x i) * log (x i)) = 2 * ∑ i, q i * x i * log (x i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => mul_assoc _ _ _
  rw [he]
  linarith [log_sum hq hs hx hn]

private lemma energy_compare (h : Network q r m g) (hx : ∀ i, 0 < x i)
    (hr : ∀ i j, i ≠ j → a * q j * multiplier s i j ≤ r i j) :
    a * production (fun i j => q i * q j * multiplier s i j) x (fun i => log (x i)) ≤
      production (fun i j => q i * r i j) x (fun i => log (x i)) := by
  unfold production
  rw [← mul_div_assoc,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (by norm_num)
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases hij : i = j
  · simp [hij]
  rw [← mul_assoc]
  have hl := mul_le_mul_of_nonneg_left (hr i j hij) (h.positive i).le
  apply mul_le_mul_of_nonneg_right (by linarith : a * (q i * q j * multiplier s i j) ≤ q i * r i j)
  rcases le_total (x i) (x j) with ht | ht
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht)
      (sub_nonpos.mpr (log_le_log (hx i) ht))
  exact mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (log_le_log (hx j) ht))

/-- The comparison ignores diagonal rates because they cancel in population fluxes. -/
lemma population_lower (h : Network q r m g) (hs : Balanced q s) (ha : 0 ≤ a)
    (hr : ∀ i j, i ≠ j → a * q j * multiplier s i j ≤ r i j) :
    PopulationBound q r (2*a) := by
  intro p hp hn
  let x := fun i => p i / q i
  have hx (i) : 0 < x i := div_pos (hp i) (h.positive i)
  have he (i) : q i * x i = p i := mul_div_cancel₀ _ (h.positive i).ne'
  have ht : ∑ i, q i * x i = 1 := by simp only [he,hn]
  have hl := (mul_le_mul_of_nonneg_left (comparison_bound h.positive h.norm hs hx ht) ha).trans
    (energy_compare h hx hr)
  rw [← population_form h.balance h.positive,mul_comm a, mul_assoc] at hl
  simpa only [he, classicalD, x, mul_assoc, mul_comm, mul_left_comm] using hl

/-! ## C. Sharpness -/

/-- The classical lower certificate transfers to the full Lindblad inequality. -/
lemma cut_lower [Nontrivial ι] (e : OrthonormalBasis ι ℂ H)
    (h : Network q r m g) (hs : Balanced q s) (ha : 0 ≤ a)
    (hr : ∀ i j, i ≠ j → a * q j * multiplier s i j ≤ r i j)
    (hi : ∀ i, 2*a ≤ outRate r i) : 2*a ≤ optimum e q r :=
  (sharp_constant e h.positive h.norm h.rates).2
    (lift_population e h (population_lower h hs ha hr) hi)

/-- Matching crossing flux gives an exact formula even with excess internal rates. -/
lemma cut_exact [Nontrivial ι] (e : OrthonormalBasis ι ℂ H)
    (h : Network q r m g) (hs : Balanced q s) (ha : 0 ≤ a)
    (hr : ∀ i j, i ≠ j → a * q j * multiplier s i j ≤ r i j)
    (hi : ∀ i, 2*a ≤ outRate r i) (hf : crossing q r s = a/2) :
    optimum e q r = 2*a := by
  have hu := cut_upper e h hs
  rw [hf] at hu
  exact le_antisymm (by linarith) (cut_lower e h hs ha hr hi)

end QuantumRelaxation.Cut
