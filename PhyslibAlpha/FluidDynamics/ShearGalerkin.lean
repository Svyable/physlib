/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!

# Fourier convergence for a nonlinear Elsasser shear

Exact finite truncations converge in absolute coefficient sum on every bounded time interval.

## i. Overview

On the periodic plane with three velocity components take the minus field
(2 sin y, 0, 0) and a vertical plus field independent of the vertical coordinate.
Both divergences vanish. Only advection of the plus field survives and the
pressure is constant. In the basis cos(x + j y), multiplication by the shear
after x differentiation shifts the integer index by one in each direction.
We use initial vertical field cos x. The nonlinear interaction is nonzero,
but the invariant shear class reduces it to a linear evolution.

We construct the coefficient solutions by the exponential series. A path of
length n from the initial mode cannot see a cutoff at or beyond n. This gives
a summable tail without assuming convergence or regularity of the solution.

## ii. Key results

- `FluidDynamics.ShearGalerkin.evolves` verifies both finite and infinite systems.
- `FluidDynamics.ShearGalerkin.convergence` gives strong convergence.

## iii. Table of contents

- A. Mode paths
- B. Evolution
- C. Strong convergence

## iv. References

* H. Goedbloed, R. Keppens and S. Poedts, Magnetohydrodynamics of Laboratory and
  Astrophysical Plasmas. [ref: goedbloed_keppens_poedts_2019]
-/

@[expose] public noncomputable section

namespace FluidDynamics.ShearGalerkin

open Real Set Filter
open scoped Topology

/-!

## A. Mode paths

-/

/-- A Fourier mode produces its two neighbors under negative shear advection. -/
lemma shift (x y : ℝ) (j : ℤ) :
    -(2 * sin y) * deriv (fun z => cos (z + j * y)) x =
    cos (x + ((j - 1 : ℤ) : ℝ) * y) - cos (x + ((j + 1 : ℤ) : ℝ) * y) := by
  rw [((hasDerivAt_id' x).add_const ((j : ℝ) * y)).cos.deriv]
  push_cast
  rw [show x + (j - 1 : ℝ) * y = x + j * y - y by ring,
    show x + (j + 1 : ℝ) * y = x + j * y + y by ring, cos_sub, cos_add (x + j * y) y]
  ring

/-- Keep modes up to a symmetric frequency cutoff. -/
def keep (N : ℕ) (j : ℤ) : Bool := decide (j.natAbs ≤ N)

/-- Signed paths starting at frequency zero with projected output at each step. -/
def path (P : ℤ → Bool) : ℕ → ℤ → ℝ
  | 0, j => if j = 0 then 1 else 0
  | n + 1, j => if P j then path P n (j + 1) - path P n (j - 1) else 0

/-- At most one new frequency per application of transport. -/
lemma support (P : ℤ → Bool) (n : ℕ) (j : ℤ) (hj : n < j.natAbs) : path P n j = 0 := by
  induction n generalizing j with
  | zero => simp [path, show j ≠ 0 by omega]
  | succ n ih =>
    rw [path, ih (j + 1) (by omega), ih (j - 1) (by omega)]
    simp

/-- Projection is invisible through order N. -/
lemma exact_order {n N : ℕ} (hn : n ≤ N) (j : ℤ) :
    path (keep N) n j = path (fun _ => true) n j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    by_cases h : j.natAbs ≤ N
    · rw [path, path, ih (by omega), ih (by omega)]
      simp [keep, h]
    rw [support _ _ _ (by omega), support _ _ _ (by omega)]

private lemma count (P : ℤ → Bool) (n : ℕ) (j : ℤ) : |path P n j| ≤ 2 ^ n := by
  induction n generalizing j with
  | zero => rw [path]; split <;> norm_num
  | succ n ih =>
    rw [path]
    split
    · exact (abs_sub _ _).trans ((add_le_add (ih _) (ih _)).trans_eq (by ring))
    · rw [abs_zero]; positivity

/-!

## B. Evolution

-/

/-- Order n contribution to the exponential solution. -/
def term (P : ℤ → Bool) (j : ℤ) (n : ℕ) (t : ℝ) : ℝ :=
  path P n j * t ^ n / n.factorial

/-- Coefficient evolution, with an arbitrary fixed projection. -/
def mode (P : ℤ → Bool) (t : ℝ) (j : ℤ) : ℝ := ∑' n, term P j n t

private lemma bound (P : ℤ → Bool) (j : ℤ) (n : ℕ) {t R : ℝ} (ht : |t| ≤ R) :
    ‖term P j n t‖ ≤ (2 * R) ^ n / n.factorial := by
  rw [term, Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg n.factorial : (0 : ℝ) ≤ _),
    mul_pow]
  exact div_le_div_of_nonneg_right
    (mul_le_mul (count P n j) (pow_le_pow_left₀ (abs_nonneg _) ht n)
      (by positivity) (by positivity)) (by positivity)

private lemma summable (P : ℤ → Bool) (j : ℤ) (t : ℝ) :
    Summable (fun n => term P j n t) :=
  (Real.summable_pow_div_factorial (2 * |t|)).of_norm_bounded fun n => bound P j n le_rfl

/-- Initial condition for all projected solutions. -/
lemma initial (P : ℤ → Bool) (j : ℤ) : mode P 0 j = if j = 0 then 1 else 0 := by
  unfold mode
  rw [tsum_eq_single 0]
  · simp [term, path]
  · intro n hn
    simp [term, hn]

/-- The series solves the projected nearest neighbor system at every retained mode. -/
lemma evolves (P : ℤ → Bool) (j : ℤ) (hj : P j = true) (t : ℝ) :
    HasDerivAt (fun s => mode P s j) (mode P t (j + 1) - mode P t (j - 1)) t := by
  let R := |t| + 1
  have hr : |t| < R := by unfold R; linarith
  let D (n : ℕ) (s : ℝ) := term P (j + 1) n s - term P (j - 1) n s
  have hd (n : ℕ) (s : ℝ) : HasDerivAt (term P j (n + 1)) (D n s) s := by
    refine ((((hasDerivAt_id' s).pow (n + 1)).const_mul
      (path P (n + 1) j)).div_const _).congr_deriv ?_
    simp only [D, term, path, hj, ↓reduceIte, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_one]
    have hp : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have hsum := (Real.summable_pow_div_factorial (2 * R)).add
    (Real.summable_pow_div_factorial (2 * R))
  have he := hasDerivAt_tsum_of_isPreconnected (g := fun n => term P j (n + 1))
    (g' := D) hsum (isOpen_Ioo (a := -R) (b := R)) isPreconnected_Ioo
    (fun n s _ => hd n s) (fun n s hs => (norm_sub_le _ _).trans
      (add_le_add (bound _ _ _ (abs_lt.mpr hs).le) (bound _ _ _ (abs_lt.mpr hs).le)))
    (abs_lt.mp hr) ((summable_nat_add_iff 1).mpr (summable P j t)) (abs_lt.mp hr)
  have eq (s : ℝ) : mode P s j = path P 0 j + ∑' n, term P j (n + 1) s := by
    rw [mode, (summable P j s).tsum_eq_zero_add]
    simp [term]
  simp only [eq]
  rw [show mode P t (j + 1) - mode P t (j - 1) = ∑' n, D n t from
    ((summable P (j + 1) t).tsum_sub (summable P (j - 1) t)).symm]
  exact he.const_add _

/-!

## C. Strong convergence

-/

/-- A discarded mode never comes back through the projected equation. -/
lemma discarded {N : ℕ} {j : ℤ} (h : N < j.natAbs) (t : ℝ) : mode (keep N) t j = 0 := by
  unfold mode
  trans ∑' _ : ℕ, (0 : ℝ)
  · apply tsum_congr
    intro n
    cases n with
    | zero => simp [term, path, show j ≠ 0 by omega]
    | succ n => simp [term, path, keep, not_le.mpr h]
  · simp

private lemma weighted (P : ℤ → Bool) (n : ℕ) (j : ℤ) {t R : ℝ} (h : |t| ≤ R) :
    ‖term P j n t‖ ≤ (1 / 2 : ℝ) ^ j.natAbs * ((4 * R) ^ n / n.factorial) := by
  have hr := (abs_nonneg _).trans h
  by_cases hj : n < j.natAbs
  · rw [term, support _ _ _ hj, zero_mul, zero_div, norm_zero]
    positivity
  apply (bound P j n h).trans
  have he : (2 * R) ^ n / (n.factorial : ℝ) =
      (1 / 2 : ℝ) ^ n * ((4 * R) ^ n / n.factorial) := by
    rw [← mul_div_assoc, ← mul_pow]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_not_gt hj)) (by positivity)

/-- Majorant for the truncation error, independent of position and time in the window. -/
def budget (R : ℝ) (N n : ℕ) : ℝ :=
  if n ≤ N then 0 else 2 * ((4 * R) ^ n / n.factorial)

private lemma budget_bound {R : ℝ} (hr : 0 ≤ R) (N n : ℕ) :
    ‖budget R N n‖ ≤ 2 * ((4 * R) ^ n / n.factorial) := by
  rw [Real.norm_eq_abs, budget]
  split
  · rw [abs_zero]; positivity
  exact le_of_eq (abs_of_nonneg (by positivity))

private lemma weights : Summable (fun j : ℤ => (1 / 2 : ℝ) ^ j.natAbs) := by
  apply Summable.of_nat_of_neg <;>
    simpa using (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1))

/-- Uniform absolute coefficient convergence on every bounded time interval.
The summability conclusion rules out a vacuous infinite sum bound. -/
lemma convergence {R : ℝ} (hr : 0 ≤ R) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ N : ℕ, ∀ t : ℝ, |t| ≤ R →
      Summable (fun j => |mode (keep N) t j - mode (fun _ => true) t j|) ∧
      ∑' j, |mode (keep N) t j - mode (fun _ => true) t j| ≤ e N := by
  let a (j : ℤ) := (1 / 2 : ℝ) ^ j.natAbs
  have hs := (Real.summable_pow_div_factorial (4 * R)).mul_left 2
  have hb (N : ℕ) : Summable (budget R N) := hs.of_norm_bounded (budget_bound hr N)
  have ht : Tendsto (fun N => ∑' n, budget R N n) atTop (𝓝 0) := by
    have hl (n : ℕ) : Tendsto (fun N => budget R N n) atTop (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop n] with N hN
      simp [budget, hN]
    simpa using tendsto_tsum_of_dominated_convergence (f := budget R) (g := fun _ => 0)
      hs hl (Eventually.of_forall (budget_bound hr))
  refine ⟨fun N => (∑' j, a j) * ∑' n, budget R N n,
    by simpa using ht.const_mul (∑' j, a j), ?_⟩
  intro N t h
  have he (j : ℤ) : |mode (keep N) t j - mode (fun _ => true) t j| ≤
      a j * ∑' n, budget R N n := by
    have hu (n : ℕ) : ‖term (keep N) j n t - term (fun _ => true) j n t‖ ≤
        a j * budget R N n := by
      unfold budget
      split
      · rename_i hn
        simp [term, exact_order hn]
      apply (norm_sub_le _ _).trans
      apply (add_le_add (weighted _ _ _ h) (weighted _ _ _ h)).trans_eq
      unfold a
      ring
    rw [mode, mode, ← (summable _ _ _).tsum_sub (summable _ _ _), ← Real.norm_eq_abs,
      ← tsum_mul_left]
    have hi : Summable (fun n => ‖term (keep N) j n t - term (fun _ => true) j n t‖) :=
      ((hb N).mul_left (a j)).of_norm_bounded (fun n => by rw [norm_norm]; exact hu n)
    exact (norm_tsum_le_tsum_norm hi).trans (hi.tsum_le_tsum hu ((hb N).mul_left _))
  have hw := weights.mul_right (∑' n, budget R N n)
  have hu : Summable (fun j => |mode (keep N) t j - mode (fun _ => true) t j|) :=
    hw.of_norm_bounded (fun j => by rw [Real.norm_eq_abs, abs_abs]; exact he j)
  dsimp only
  rw [← tsum_mul_right]
  exact ⟨hu, hu.tsum_le_tsum he hw⟩

end FluidDynamics.ShearGalerkin
