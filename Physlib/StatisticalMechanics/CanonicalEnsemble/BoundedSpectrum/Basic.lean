/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Tactic

/-!
# Gibbs variance of a finite spectrum

The energy variance of a finite spectrum under its own Gibbs weights, and three upper bounds.

## i. Overview

Let `x i = E i / (k_B T)` be the energies of finitely many levels, counted with degeneracy and
measured in units of the temperature. The variance of `x` under the weights proportional to
`exp (- x i)` is the heat capacity of the system in units of `k_B`. The weights depend on the
energies, so this is not the variance of a fixed distribution.

This file sets up the variance and bounds it in three regimes. A spectrum of width at most `L`
has variance at most `L ^ 2 / 4`, which is the inequality of Popoviciu. For few levels the ceiling
is out of reach, and a single ground level with every other level at the cap is optimal. Without a
cap the variance is at most `t ^ 2 / 4 - 1`, where `t` solves a transcendental equation.
The last bound is the known optimum of a thermometer with a fixed number of levels.

## ii. Key results

- `gibbsVariance` is the variance of a spectrum under its own Gibbs weights.
- `gibbsVariance_le_sq_div_four_of_width` is the ceiling `L ^ 2 / 4`.
- `gibbsVariance_eq_sq_div_four_iff` says exactly which spectra reach the ceiling.
- `gibbsVariance_le_of_single_ground` is the sharp bound when one ground level is optimal.
- `gibbsVariance_le_uncapped` is the bound without a cap on the width.

## iii. Table of contents

- A. The Gibbs variance
- B. The ceiling
- C. A tangency inequality for the exponential
- D. One ground level
- E. No cap on the width

## iv. References

* T. Popoviciu, Sur les équations algébriques ayant toutes leurs racines réelles,
  Mathematica (Cluj) 9 (1935), 129-145, for the bound of a variance by a quarter of the squared
  range.
* L. A. Correa, M. Mehboudi, G. Adesso and A. Sanpera, Individual quantum probes for optimal
  thermometry, Phys. Rev. Lett. 114, 220405 (2015), arXiv:1411.2437.
* D. Reeb and M. M. Wolf, Tight bound on relative entropy by entropy difference,
  arXiv:1304.0036, for the same maximal variance.
-/

@[expose] public section

namespace CanonicalEnsemble.BoundedSpectrum

open Real Finset

variable {ι : Type*} [Fintype ι]

/-!

## A. The Gibbs variance

-/

/-- The partition function of a spectrum of energies measured in units of the temperature. -/
noncomputable def gibbsZ (x : ι → ℝ) : ℝ := ∑ i, exp (-x i)

/-- The mean of a spectrum under its own Gibbs weights. -/
noncomputable def gibbsMean (x : ι → ℝ) : ℝ := (∑ i, exp (-x i) * x i) / gibbsZ x

/-- The variance of a spectrum under its own Gibbs weights. This is the heat capacity in units
of the Boltzmann constant. -/
noncomputable def gibbsVariance (x : ι → ℝ) : ℝ :=
  (∑ i, exp (-x i) * (x i - gibbsMean x) ^ 2) / gibbsZ x

lemma gibbsZ_pos [Nonempty ι] (x : ι → ℝ) : 0 < gibbsZ x :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

lemma sum_exp_mul_sub_gibbsMean [Nonempty ι] (x : ι → ℝ) :
    ∑ i, exp (-x i) * (x i - gibbsMean x) = 0 := by
  have hZ := (gibbsZ_pos x).ne'
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  rw [show ∑ i, exp (-x i) = gibbsZ x from rfl, gibbsMean, mul_div_cancel₀ _ hZ, sub_self]

lemma sum_exp_mul_sq_sub_gibbsMean [Nonempty ι] (x : ι → ℝ) :
    ∑ i, exp (-x i) * (x i - gibbsMean x) ^ 2 = gibbsZ x * gibbsVariance x := by
  rw [gibbsVariance, mul_div_cancel₀ _ (gibbsZ_pos x).ne']

lemma gibbsVariance_nonneg [Nonempty ι] (x : ι → ℝ) : 0 ≤ gibbsVariance x :=
  div_nonneg (sum_nonneg fun i _ => by positivity) (gibbsZ_pos x).le

/-- The second moment about any point `c`, by the parallel axis identity. -/
lemma sum_exp_mul_sq_sub [Nonempty ι] (x : ι → ℝ) (c : ℝ) :
    ∑ i, exp (-x i) * (x i - c) ^ 2 =
      gibbsZ x * (gibbsVariance x + (gibbsMean x - c) ^ 2) := by
  have h : ∀ i, exp (-x i) * (x i - c) ^ 2 = exp (-x i) * (x i - gibbsMean x) ^ 2
      + 2 * (gibbsMean x - c) * (exp (-x i) * (x i - gibbsMean x))
      + (gibbsMean x - c) ^ 2 * exp (-x i) := fun i => by ring
  simp_rw [h, sum_add_distrib, ← mul_sum]
  rw [sum_exp_mul_sq_sub_gibbsMean, sum_exp_mul_sub_gibbsMean,
    show ∑ i, exp (-x i) = gibbsZ x from rfl]
  ring

/-- A bound on the second moment about any point bounds the variance. -/
lemma gibbsVariance_le_of_sum_nonpos [Nonempty ι] (x : ι → ℝ) (c B : ℝ)
    (h : ∑ i, exp (-x i) * ((x i - c) ^ 2 - B) ≤ 0) : gibbsVariance x ≤ B := by
  have hZ := gibbsZ_pos x
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at h
  rw [sum_exp_mul_sq_sub, show ∑ i, exp (-x i) = gibbsZ x from rfl, ← mul_sub] at h
  nlinarith [sq_nonneg (gibbsMean x - c), nonpos_of_mul_nonpos_right h hZ]

/-- The first two moments about `c` identify the mean and the variance. -/
lemma gibbsVariance_eq_of_sum_eq [Nonempty ι] (x : ι → ℝ) (c B : ℝ)
    (h1 : ∑ i, exp (-x i) * (x i - c) = 0)
    (h2 : ∑ i, exp (-x i) * ((x i - c) ^ 2 - B) = 0) :
    gibbsMean x = c ∧ gibbsVariance x = B := by
  have hZ := (gibbsZ_pos x).ne'
  have hm : gibbsMean x = c := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul] at h1
    rw [gibbsMean, div_eq_iff hZ]
    simp only [gibbsZ]; linarith
  refine ⟨hm, ?_⟩
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at h2
  rw [sum_exp_mul_sq_sub, hm, show ∑ i, exp (-x i) = gibbsZ x from rfl, ← mul_sub] at h2
  have := (mul_eq_zero.1 h2).resolve_left hZ
  linarith

/-- The variance is the mean square minus the square of the mean. -/
lemma gibbsVariance_eq_moments [Nonempty ι] (x : ι → ℝ) :
    gibbsVariance x = (∑ i, x i ^ 2 * exp (-x i)) / (∑ i, exp (-x i)) -
      ((∑ i, x i * exp (-x i)) / (∑ i, exp (-x i))) ^ 2 := by
  have hZ := (gibbsZ_pos x).ne'
  have h := sum_exp_mul_sq_sub x 0
  have hm : (∑ i, x i * exp (-x i)) / (∑ i, exp (-x i)) = gibbsMean x := by
    simp only [gibbsMean, gibbsZ, mul_comm]
  rw [hm, show ∑ i, exp (-x i) = gibbsZ x from rfl]
  simp only [sub_zero] at h
  rw [show ∑ i, x i ^ 2 * exp (-x i) = ∑ i, exp (-x i) * x i ^ 2 from
    sum_congr rfl fun i _ => mul_comm _ _, h]
  field_simp; ring

/-- A shift of all energies shifts the mean and keeps the variance. -/
lemma gibbs_add_const [Nonempty ι] (x : ι → ℝ) (a : ℝ) :
    gibbsMean (fun i => x i + a) = gibbsMean x + a ∧
    gibbsVariance (fun i => x i + a) = gibbsVariance x := by
  have e : ∀ i, exp (-(x i + a)) = exp (-a) * exp (-x i) := fun i => by
    rw [← exp_add]; ring_nf
  apply gibbsVariance_eq_of_sum_eq
  · simp_rw [e, add_sub_add_right_eq_sub, mul_assoc, ← mul_sum]
    rw [sum_exp_mul_sub_gibbsMean, mul_zero]
  · simp_rw [e, add_sub_add_right_eq_sub, mul_assoc, ← mul_sum, mul_sub, sum_sub_distrib,
      ← sum_mul]
    rw [sum_exp_mul_sq_sub_gibbsMean, gibbsZ]; ring

lemma gibbsVariance_add_const [Nonempty ι] (x : ι → ℝ) (a : ℝ) :
    gibbsVariance (fun i => x i + a) = gibbsVariance x := (gibbs_add_const x a).2

/-- A spectrum of width at most `L` can be shifted into `[0, L]` with its ground level at zero. -/
lemma exists_shift_of_width_le [Nonempty ι] (x : ι → ℝ) (L : ℝ) (hw : ∀ i j, x i - x j ≤ L) :
    ∃ i₀ a, x i₀ + a = 0 ∧ ∀ i, x i + a ∈ Set.Icc 0 L := by
  obtain ⟨i₀, h⟩ := Finite.exists_min x
  exact ⟨i₀, -x i₀, by ring, fun i => ⟨by linarith [h i], by linarith [hw i i₀]⟩⟩

/-!

## B. The ceiling

-/

lemma gibbsVariance_le_sq_div_four [Nonempty ι] (x : ι → ℝ) (L : ℝ)
    (hx : ∀ i, x i ∈ Set.Icc 0 L) : gibbsVariance x ≤ L ^ 2 / 4 := by
  apply gibbsVariance_le_of_sum_nonpos x (L / 2)
  refine sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le ?_
  nlinarith [mul_nonneg (hx i).1 (sub_nonneg.2 (hx i).2)]

/-- **Popoviciu ceiling.** A spectrum of width at most `L` has variance at most `L ^ 2 / 4`. -/
lemma gibbsVariance_le_sq_div_four_of_width [Nonempty ι] (x : ι → ℝ) (L : ℝ)
    (hw : ∀ i j, x i - x j ≤ L) : gibbsVariance x ≤ L ^ 2 / 4 := by
  obtain ⟨_, a, -, h⟩ := exists_shift_of_width_le x L hw
  rw [← gibbsVariance_add_const x a]
  exact gibbsVariance_le_sq_div_four _ L h

/-- The ceiling is reached exactly when every level lies at an end of the interval and the two
ends carry equal weight. -/
lemma gibbsVariance_eq_sq_div_four_iff [Nonempty ι] {x : ι → ℝ} {L : ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 0 L) :
    gibbsVariance x = L ^ 2 / 4 ↔ gibbsMean x = L / 2 ∧ ∀ i, x i = 0 ∨ x i = L := by
  have key : ∑ i, exp (-x i) * (x i * (L - x i)) =
      gibbsZ x * (L ^ 2 / 4 - gibbsVariance x - (gibbsMean x - L / 2) ^ 2) := by
    have h := sum_exp_mul_sq_sub x (L / 2)
    have e : ∀ i, exp (-x i) * (x i * (L - x i)) =
        L ^ 2 / 4 * exp (-x i) - exp (-x i) * (x i - L / 2) ^ 2 := fun i => by ring
    simp_rw [e, sum_sub_distrib, ← mul_sum]
    rw [h, show ∑ i, exp (-x i) = gibbsZ x from rfl]; ring
  have hpos : ∀ i ∈ univ, 0 ≤ exp (-x i) * (x i * (L - x i)) := fun i _ =>
    mul_nonneg (exp_pos _).le (mul_nonneg (hx i).1 (sub_nonneg.2 (hx i).2))
  have hZ := gibbsZ_pos x
  constructor
  · intro h
    have h0 := Finset.sum_nonneg hpos
    rw [key, h] at h0
    have h1 : (gibbsMean x - L / 2) ^ 2 = 0 :=
      le_antisymm (by have := nonneg_of_mul_nonneg_right h0 hZ; linarith) (sq_nonneg _)
    refine ⟨by linarith [pow_eq_zero_iff two_ne_zero |>.1 h1], fun i => ?_⟩
    rw [h, h1, sub_self, sub_zero, mul_zero] at key
    have := (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg hpos).1 key i (mem_univ i))
      ).resolve_left (exp_pos _).ne'
    exact (mul_eq_zero.1 this).imp_right fun h => by linarith
  · rintro ⟨h1, h2⟩
    have : ∑ i, exp (-x i) * (x i * (L - x i)) = 0 :=
      Finset.sum_eq_zero fun i _ => by rcases h2 i with h | h <;> simp [h]
    rw [key, h1, sub_self] at this
    have := (mul_eq_zero.1 this).resolve_left hZ.ne'
    linarith

/-!

## C. A tangency inequality for the exponential

-/

lemma two_sub_mul_exp_le {u : ℝ} (hu : 0 ≤ u) : (2 - u) * exp u ≤ 2 + u := by
  have h : MonotoneOn (fun u : ℝ => 2 + u - (2 - u) * exp u) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro t ht
    have : HasDerivAt (fun u : ℝ => 2 + u - (2 - u) * exp u)
      (1 - ((0-1) * exp t + (2 - t) * exp t)) t := by
      have := ((hasDerivAt_id t).const_add 2).sub
        (((hasDerivAt_const t (2:ℝ)).sub (hasDerivAt_id t)).mul (Real.hasDerivAt_exp t))
      exact this
    rw [this.deriv]
    have h1 := Real.add_one_le_exp (-t)
    have h2 : exp (-t) * exp t = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos t]
  have := h (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hu) hu
  simp at this; linarith

/-- A parabola stays below an exponential that touches it at zero, on the range needed for
spectra below the cap. -/
lemma tangency {A D u : ℝ} (hD : 0 ≤ D) (hD2 : D ≤ 2) (hu : 0 ≤ u) (hA : u + D ≤ 2 * A) :
    (A - u) ^ 2 - A ^ 2 + A * D ≤ A * D * exp (-u) := by
  have h1 := two_sub_mul_exp_le hu
  have h2 : exp (-u) * exp u = 1 := by rw [← exp_add]; simp
  have h3 : 2 - u ≤ (2 + u) * exp (-u) := by
    have := mul_le_mul_of_nonneg_right h1 (exp_pos (-u)).le
    nlinarith
  have h4 := Real.add_one_le_exp (-u)
  have h5 : exp (-u) ≤ 1 := by simpa using hu
  have a1 : 0 ≤ (2 * A - (u + D)) * (2 * u - D * (1 - exp (-u))) := by
    apply mul_nonneg (by linarith); nlinarith
  have a2 : 0 ≤ D * (2 * u - (u + D) * (1 - exp (-u))) := by
    apply mul_nonneg hD; nlinarith
  nlinarith

/-- The same comparison on the other side of the point of contact. -/
lemma tangency_neg {A v : ℝ} (hA : 1 ≤ A) (hv : 0 ≤ v) :
    (A + v) ^ 2 - A ^ 2 + A * 2 ≤ A * 2 * exp v := by
  have := Real.quadratic_le_exp_of_nonneg hv
  nlinarith

/-- A sum bounded by its ground term plus a uniform bound on the other terms. -/
lemma sum_le_ground_add (f : ι → ℝ) (i₀ : ι) (M : ℝ) (h : ∀ i, f i ≤ M) :
    ∑ i, f i ≤ f i₀ + (Fintype.card ι - 1) * M := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  gcongr
  calc _ ≤ _ := Finset.sum_le_card_nsmul _ _ M fun i _ => h i
    _ = _ := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), nsmul_eq_mul, Finset.card_univ,
        Nat.cast_sub (Fintype.card_pos_iff.2 ⟨i₀⟩), Nat.cast_one]

/-!

## D. One ground level

-/

/-- The variance of a spectrum with `k` ground levels and `m` levels at height `L`. -/
noncomputable def twoLevelVariance (k m L : ℝ) : ℝ :=
  L ^ 2 * (k * (m * exp (-L))) / (k + m * exp (-L)) ^ 2

/-- If the `n - 1` levels at the cap carry at most the weight of the ground level, and the cap is
low enough for its last inequality, then one ground level below `n - 1` levels at the cap is
optimal. -/
lemma gibbsVariance_le_of_single_ground [Nonempty ι] (x : ι → ℝ) (L : ℝ)
    (hw : ∀ i j, x i - x j ≤ L)
    (hpop : (Fintype.card ι - 1 : ℝ) * exp (-L) ≤ 1)
    (hcold : L * (1 - (Fintype.card ι - 1 : ℝ) * exp (-L)) ≤
      2 * (1 + (Fintype.card ι - 1 : ℝ) * exp (-L))) :
    gibbsVariance x ≤ twoLevelVariance 1 (Fintype.card ι - 1) L := by
  obtain ⟨i₀, a, h0, h⟩ := exists_shift_of_width_le x L hw
  rw [← gibbsVariance_add_const x a]
  have hn : (0 : ℝ) ≤ Fintype.card ι - 1 := by
    have : 1 ≤ Fintype.card ι := Fintype.card_pos
    have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast this
    linarith
  have hL : 0 ≤ L := (h i₀).1.trans (h i₀).2
  set m : ℝ := Fintype.card ι - 1
  set w : ℝ := m * exp (-L) with hwdef
  have hw0 : 0 ≤ w := by positivity
  set q : ℝ := w / (1 + w) with hq
  have hq0 : 0 ≤ q := by positivity
  have hqw : q * (1 + w) = w := by rw [hq]; field_simp
  have hq2 : 2 * q ≤ 1 := by
    rw [hq, mul_div_assoc', div_le_one (by positivity)]; linarith
  have hD2 : L * (1 - 2 * q) ≤ 2 := by
    have : L * (1 - 2 * q) = L * (1 - w) / (1 + w) := by rw [hq]; field_simp; ring
    rw [this, div_le_iff₀ (by positivity)]; exact hcold
  have hB : twoLevelVariance 1 m L = L ^ 2 * (q * (1 - q)) := by
    rw [twoLevelVariance, ← hwdef, hq]; field_simp; ring
  rw [hB]
  apply gibbsVariance_le_of_sum_nonpos _ (L * q)
  refine (sum_le_ground_add _ i₀ (exp (-L) * (L ^ 2 * ((1 - q) * (1 - 2 * q))))
    fun i => ?_).trans ?_
  · have ht := tangency (A := L * (1 - q)) (D := L * (1 - 2 * q)) (u := L - (x i + a))
      (mul_nonneg hL (by linarith)) hD2 (by linarith [(h i).2]) (by linarith [(h i).1])
    have he : exp (-(x i + a)) * exp (-(L - (x i + a))) = exp (-L) := by
      rw [← exp_add]; ring_nf
    have := mul_le_mul_of_nonneg_left ht (exp_pos (-(x i + a))).le
    calc _ = exp (-(x i + a)) * ((L * (1 - q) - (L - (x i + a))) ^ 2 - (L * (1 - q)) ^ 2 +
          L * (1 - q) * (L * (1 - 2 * q))) := by ring
      _ ≤ _ := this
      _ = (exp (-(x i + a)) * exp (-(L - (x i + a)))) *
          (L * (1 - q) * (L * (1 - 2 * q))) := by ring
      _ = _ := by rw [he]; ring
  · simp only [h0, neg_zero, exp_zero]
    have : m * (exp (-L) * (L ^ 2 * ((1 - q) * (1 - 2 * q)))) =
      w * (1 - q) * (L ^ 2 * (1 - 2 * q)) := by rw [hwdef]; ring
    rw [this, show w * (1 - q) = q by linarith [hqw]]
    exact le_of_eq (by ring)

/-!

## E. No cap on the width

-/

/-- **Uncapped bound.** Without a cap the variance is at most `t ^ 2 / 4 - 1` for every `t` past
the root of `(n - 1) * exp (- t) * (t + 2) = t - 2`. -/
lemma gibbsVariance_le_uncapped [Nonempty ι] (x : ι → ℝ) (t : ℝ) (ht : 2 ≤ t)
    (hcrit : (Fintype.card ι - 1 : ℝ) * exp (-t) * (t + 2) ≤ t - 2) :
    gibbsVariance x ≤ t ^ 2 / 4 - 1 := by
  obtain ⟨i₀, h⟩ := Finite.exists_min x
  rw [← gibbsVariance_add_const x (-x i₀)]
  apply gibbsVariance_le_of_sum_nonpos _ ((t - 2) / 2)
  refine (sum_le_ground_add _ i₀ (exp (-t) * (t + 2)) fun i => ?_).trans ?_
  · have key : ((t + 2) / 2 - (t - (x i + -x i₀))) ^ 2 - ((t + 2) / 2) ^ 2 + (t + 2) / 2 * 2 ≤
        (t + 2) / 2 * 2 * exp (-(t - (x i + -x i₀))) := by
      rcases le_total (x i + -x i₀) t with hu | hu
      · exact tangency (by norm_num) le_rfl (by linarith) (by linarith [h i])
      · have := tangency_neg (A := (t + 2) / 2) (v := (x i + -x i₀) - t) (by linarith)
          (by linarith)
        convert this using 2 <;> ring_nf
    have he : exp (-(x i + -x i₀)) * exp (-(t - (x i + -x i₀))) = exp (-t) := by
      rw [← exp_add]; ring_nf
    have := mul_le_mul_of_nonneg_left key (exp_pos (-(x i + -x i₀))).le
    calc _ = exp (-(x i + -x i₀)) * (((t + 2) / 2 - (t - (x i + -x i₀))) ^ 2 -
          ((t + 2) / 2) ^ 2 + (t + 2) / 2 * 2) := by ring
      _ ≤ _ := this
      _ = (exp (-(x i + -x i₀)) * exp (-(t - (x i + -x i₀)))) * (t + 2) := by ring
      _ = _ := by rw [he]
  · simp only [add_neg_cancel, neg_zero, exp_zero]
    nlinarith

end CanonicalEnsemble.BoundedSpectrum
