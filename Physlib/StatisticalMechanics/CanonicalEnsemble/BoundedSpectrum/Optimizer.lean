/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.StatisticalMechanics.CanonicalEnsemble.BoundedSpectrum.Exchange
public import Mathlib.Data.Set.Card

/-!
# Spectra of maximal Gibbs variance under a width cap

Every spectrum of maximal Gibbs variance under a binding width cap has at most three energies.

## i. Overview

Fix a finite number `n` of levels and a cap `L` on the width of the spectrum. A spectrum of maximal
variance exists by compactness. When the cap binds, the two ends of an optimal spectrum are
exactly `L` apart, and all levels except at most one lie at the two ends. The problem over `n` real
energies therefore reduces to a choice of two integers and one real number.

## ii. Key results

- `IsOptimalSpectrum` is the property of having maximal variance under the cap.
- `exists_isOptimalSpectrum` shows that such spectra exist.
- `IsOptimalSpectrum.exists_width_eq` shows that a binding cap is attained.
- `IsOptimalSpectrum.levels` puts all levels but at most one at the two ends.
- `IsOptimalSpectrum.card_levels_le_three` bounds the number of distinct energies by three.
- `isGreatest_iff_threeLevel` reduces the maximum to three-level spectra.

## iii. Table of contents

- A. Optimal spectra
- B. Conditions on the levels
- C. A binding cap is attained
- D. At most three energies
- E. Reduction to three-level spectra

## iv. References

* L. A. Correa, M. Mehboudi, G. Adesso and A. Sanpera, Individual quantum probes for optimal
  thermometry, Phys. Rev. Lett. 114, 220405 (2015), arXiv:1411.2437.
-/

@[expose] public section

namespace CanonicalEnsemble.BoundedSpectrum

open Real Finset Filter Topology

variable {ι : Type*} [Fintype ι]

/-!

## A. Optimal spectra

-/

/-- A spectrum of width at most `L` whose Gibbs variance is maximal among all such spectra with
the same number of levels. -/
def IsOptimalSpectrum (L : ℝ) (x : ι → ℝ) : Prop :=
  (∀ i j, x i - x j ≤ L) ∧
    ∀ y : ι → ℝ, (∀ i j, y i - y j ≤ L) → gibbsVariance y ≤ gibbsVariance x

lemma IsOptimalSpectrum.add_const [Nonempty ι] {L : ℝ} {x : ι → ℝ} (h : IsOptimalSpectrum L x)
    (a : ℝ) : IsOptimalSpectrum L (fun i => x i + a) :=
  ⟨fun i j => by simpa using h.1 i j, fun y hy => by
    rw [gibbsVariance_add_const]; exact h.2 y hy⟩

lemma continuous_gibbsVariance [Nonempty ι] : Continuous (gibbsVariance : (ι → ℝ) → ℝ) := by
  have h1 : Continuous (gibbsZ : (ι → ℝ) → ℝ) := by unfold gibbsZ; fun_prop
  have h2 : Continuous (gibbsMean : (ι → ℝ) → ℝ) := by
    have h : Continuous fun x : ι → ℝ => ∑ i, exp (-x i) * x i := by fun_prop
    exact h.div h1 fun x => (gibbsZ_pos x).ne'
  have h : Continuous fun x : ι → ℝ => ∑ i, exp (-x i) * (x i - gibbsMean x) ^ 2 := by fun_prop
  exact h.div h1 fun x => (gibbsZ_pos x).ne'

/-- A spectrum of maximal variance exists for every cap. -/
lemma exists_isOptimalSpectrum [Nonempty ι] {L : ℝ} (hL : 0 ≤ L) :
    ∃ x : ι → ℝ, IsOptimalSpectrum L x := by
  obtain ⟨x, hx, hmax⟩ := (isCompact_univ_pi fun _ : ι => isCompact_Icc (a := (0:ℝ)) (b := L)
    ).exists_isMaxOn ⟨fun _ => 0, fun _ _ => ⟨le_rfl, hL⟩⟩
    (continuous_gibbsVariance (ι := ι)).continuousOn
  refine ⟨x, fun i j => ?_, fun y hy => ?_⟩
  · linarith [(hx i trivial).2, (hx j trivial).1]
  · obtain ⟨_, a, -, h⟩ := exists_shift_of_width_le y L hy
    rw [← gibbsVariance_add_const y a]
    exact hmax fun i _ => h i

lemma IsOptimalSpectrum.le_of_mem {L : ℝ} {x y : ι → ℝ} (h : IsOptimalSpectrum L x)
    (hy : ∀ i, y i ∈ Set.Icc 0 L) : gibbsVariance y ≤ gibbsVariance x :=
  h.2 y fun i j => by linarith [(hy i).2, (hy j).1]

/-!

## B. Conditions on the levels

-/

lemma eventually_mem_Icc {L t : ℝ} (ht : t ∈ Set.Ioo 0 L) (a : ℝ) :
    ∀ᶠ h in 𝓝 (0:ℝ), t + h * a ∈ Set.Icc 0 L := by
  have : ContinuousAt (fun h : ℝ => t + h * a) 0 := by fun_prop
  exact this.eventually_mem (by simpa using Icc_mem_nhds ht.1 ht.2)

/-- The first order condition at a level strictly between the two ends. -/
lemma IsOptimalSpectrum.interior [Nonempty ι] {L : ℝ} {x : ι → ℝ} (h : IsOptimalSpectrum L x)
    (hx : ∀ i, x i ∈ Set.Icc 0 L) {i : ι} (hi : x i ∈ Set.Ioo 0 L) :
    (x i - gibbsMean x - 1) ^ 2 = 1 + gibbsVariance x := by
  classical
  have := first_order_two_sided x (Pi.single i 1) (by
    filter_upwards [eventually_mem_Icc hi 1] with h' hh
    refine h.le_of_mem fun j => ?_
    by_cases hj : j = i
    · subst hj; simpa using hh
    · simpa [hj] using hx j)
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
    phi₁] at this
  have := (mul_eq_zero.1 this).resolve_left (exp_pos _).ne'
  linarith

/-- The first order condition at a level at the cap. -/
lemma IsOptimalSpectrum.at_cap [Nonempty ι] {L : ℝ} (hL : 0 < L) {x : ι → ℝ}
    (h : IsOptimalSpectrum L x) (hx : ∀ i, x i ∈ Set.Icc 0 L) {i : ι} (hi : x i = L) :
    (x i - gibbsMean x - 1) ^ 2 ≤ 1 + gibbsVariance x := by
  classical
  have := first_order_left x (Pi.single i 1) (by
    have h1 : ∀ᶠ h' in 𝓝[<] (0:ℝ), -L < h' :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith))
    filter_upwards [h1, self_mem_nhdsWithin] with h' hh hh'
    refine h.le_of_mem fun j => ?_
    by_cases hj : j = i
    · subst hj
      simp only [Pi.single_eq_same, mul_one, hi]
      exact ⟨by linarith, by linarith [Set.mem_Iio.1 hh']⟩
    · simpa [hj] using hx j)
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
    phi₁] at this
  have := nonneg_of_mul_nonneg_right this (exp_pos _)
  linarith

/-- The first order condition at a ground level. -/
lemma IsOptimalSpectrum.at_ground [Nonempty ι] {L : ℝ} (hL : 0 < L) {x : ι → ℝ}
    (h : IsOptimalSpectrum L x) (hx : ∀ i, x i ∈ Set.Icc 0 L) {i : ι} (hi : x i = 0) :
    1 + gibbsVariance x ≤ (gibbsMean x + 1) ^ 2 := by
  classical
  have := first_order_left x (Pi.single i (-1)) (by
    have h1 : ∀ᶠ h' in 𝓝[<] (0:ℝ), -L < h' :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith))
    filter_upwards [h1, self_mem_nhdsWithin] with h' hh hh'
    refine h.le_of_mem fun j => ?_
    by_cases hj : j = i
    · subst hj
      simp only [Pi.single_eq_same, hi]
      exact ⟨by linarith [Set.mem_Iio.1 hh'], by linarith⟩
    · simpa [hj] using hx j)
  simp only [Pi.single_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
    phi₁, hi, neg_zero, exp_zero] at this
  linarith

/-- The second order condition at a level strictly between the two ends. -/
lemma IsOptimalSpectrum.interior_low [Nonempty ι] {L : ℝ} {x : ι → ℝ}
    (h : IsOptimalSpectrum L x) (hx : ∀ i, x i ∈ Set.Icc 0 L) {i : ι} (hi : x i ∈ Set.Ioo 0 L)
    {s : ℝ} (hs : 0 < s) (hsV : s ^ 2 = 1 + gibbsVariance x) (hlow : x i - gibbsMean x = 1 - s) :
    gibbsZ x ≤ exp (-x i) * s := by
  classical
  have := second_order x (Pi.single i 1) (by
    filter_upwards [eventually_mem_Icc hi 1] with h' hh
    refine h.le_of_mem fun j => ?_
    by_cases hj : j = i
    · subst hj; simpa using hh
    · simpa [hj] using hx j)
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
    phi₂, psi₁, ite_pow, one_pow, zero_pow two_ne_zero, hlow, ← hsV] at this
  have h2 : 0 < exp (-x i) * s := by positivity
  nlinarith

/-- At most one level lies strictly between the two ends and below the mean. -/
lemma IsOptimalSpectrum.interior_low_unique [Nonempty ι] {L : ℝ} {x : ι → ℝ}
    (h : IsOptimalSpectrum L x) (hx : ∀ i, x i ∈ Set.Icc 0 L) {i j : ι}
    (hi : x i ∈ Set.Ioo 0 L) {s : ℝ} (hs : 0 < s) (hsV : s ^ 2 = 1 + gibbsVariance x)
    (hlow : x i - gibbsMean x = 1 - s) (hlow' : x j - gibbsMean x = 1 - s) : i = j := by
  classical
  by_contra hij
  have hxij : x i = x j := by linarith
  have hj : x j ∈ Set.Ioo 0 L := hxij ▸ hi
  have := second_order x (fun k => if k = i then 1 else if k = j then -1 else 0) (by
    filter_upwards [eventually_mem_Icc hi 1, eventually_mem_Icc hj (-1)] with h' hh hh'
    refine h.le_of_mem fun k => ?_
    by_cases hk : k = i
    · subst hk; simpa using hh
    by_cases hk' : k = j
    · subst hk'; simpa [hk] using hh'
    · simpa [hk, hk'] using hx k)
  have e1 : ∑ k, (if k = i then (1:ℝ) else if k = j then -1 else 0) ^ 2 *
      phi₂ (gibbsMean x) (gibbsVariance x) (x k) =
      phi₂ (gibbsMean x) (gibbsVariance x) (x i) + phi₂ (gibbsMean x) (gibbsVariance x) (x j) := by
    rw [Fintype.sum_eq_add i j hij fun k hk => by simp [hk.1, hk.2]]
    simp [Ne.symm hij]
  have e2 : ∑ k, (if k = i then (1:ℝ) else if k = j then -1 else 0) *
      psi₁ (gibbsMean x) (x k) = psi₁ (gibbsMean x) (x i) - psi₁ (gibbsMean x) (x j) := by
    rw [Fintype.sum_eq_add i j hij fun k hk => by simp [hk.1, hk.2]]
    simp [Ne.symm hij]; ring
  rw [e1, e2, hxij, sub_self] at this
  have h3 : phi₂ (gibbsMean x) (gibbsVariance x) (x j) = exp (-x j) * (2 * s) := by
    rw [phi₂, hlow', ← hsV]; ring
  rw [h3] at this
  have : 0 < gibbsZ x * (exp (-x j) * (2 * s) + exp (-x j) * (2 * s)) := by
    have := gibbsZ_pos x
    positivity
  linarith

lemma exists_scale [Nonempty ι] (x : ι → ℝ) : ∃ s : ℝ, 1 ≤ s ∧ s ^ 2 = 1 + gibbsVariance x := by
  have := gibbsVariance_nonneg x
  exact ⟨√(1 + gibbsVariance x), by rw [Real.one_le_sqrt]; linarith, Real.sq_sqrt (by linarith)⟩

lemma IsOptimalSpectrum.interior_cases [Nonempty ι] {L : ℝ} {x : ι → ℝ}
    (h : IsOptimalSpectrum L x) (hx : ∀ i, x i ∈ Set.Icc 0 L) {i : ι} (hi : x i ∈ Set.Ioo 0 L)
    {s : ℝ} (hsV : s ^ 2 = 1 + gibbsVariance x) :
    x i - gibbsMean x = 1 - s ∨ x i - gibbsMean x = 1 + s := by
  have := h.interior hx hi
  rw [← hsV, sq_eq_sq_iff_eq_or_eq_neg] at this
  rcases this with h | h
  · right; linarith
  · left; linarith

/-!

## C. A binding cap is attained

-/

lemma exp_neg_mul_add_two_le {t L : ℝ} (ht : 0 ≤ t) (htL : t ≤ L) :
    exp (-L) * (L + 2) ≤ exp (-t) * (t + 2) := by
  have h1 := Real.add_one_le_exp (L - t)
  have h2 : exp (-t) = exp (-L) * exp (L - t) := by rw [← exp_add]; ring_nf
  rw [h2, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (exp_pos _).le

/-- An optimal spectrum that stays clear of both ends solves the uncapped critical equation. -/
lemma IsOptimalSpectrum.critical_of_all_interior [Nontrivial ι] {L : ℝ} {x : ι → ℝ}
    (h : IsOptimalSpectrum L x) (hx : ∀ i, x i ∈ Set.Ioo 0 L) :
    ∃ t, 0 ≤ t ∧ t < L ∧ (Fintype.card ι - 1 : ℝ) * exp (-t) * (t + 2) = t - 2 := by
  classical
  have hx' : ∀ i, x i ∈ Set.Icc 0 L := fun i => ⟨(hx i).1.le, (hx i).2.le⟩
  obtain ⟨s, hs1, hsV⟩ := exists_scale x
  have hcases := fun i => h.interior_cases hx' (hx i) hsV
  have hsum := sum_psi_self x
  by_cases hlow : ∃ i, x i - gibbsMean x = 1 - s
  · obtain ⟨i, hi⟩ := hlow
    have hhi : ∀ j ≠ i, x j - gibbsMean x = 1 + s := fun j hj =>
      (hcases j).resolve_left fun hj' =>
        hj (h.interior_low_unique hx' (hx i) (by linarith) hsV hi hj').symm
    obtain ⟨j, hj⟩ := exists_ne i
    refine ⟨2 * s, by linarith, ?_, ?_⟩
    · linarith [hhi j hj, (hx j).2, (hx i).1]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_congr rfl
        (g := fun _ => exp (-x i) * exp (-(2 * s)) * (1 + s)) fun j hj => by
          rw [psi, hhi j (Finset.ne_of_mem_erase hj), ← exp_add]
          congr 2
          linarith [hhi j (Finset.ne_of_mem_erase hj)]] at hsum
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one, psi, hi] at hsum
      have : exp (-x i) * ((1 - s) + (Fintype.card ι - 1 : ℝ) * exp (-(2 * s)) * (1 + s)) = 0 := by
        rw [← hsum]; ring
      have := (mul_eq_zero.1 this).resolve_left (exp_pos _).ne'
      linarith
  · push Not at hlow
    have : 0 < ∑ i, psi (gibbsMean x) (x i) := Finset.sum_pos (fun i _ => by
      rw [psi, (hcases i).resolve_left (hlow i)]
      have := exp_pos (-x i)
      positivity) Finset.univ_nonempty
    linarith

/-- The cap `L` is at most the optimal gap of `n` levels without a cap. -/
def CapBinds (n L : ℝ) : Prop := L - 2 ≤ (n - 1) * exp (-L) * (L + 2)

/-- If the cap binds then every optimal spectrum has width exactly `L`. -/
lemma IsOptimalSpectrum.exists_width_eq [Nontrivial ι] {L : ℝ} {x : ι → ℝ}
    (h : IsOptimalSpectrum L x) (hb : CapBinds (Fintype.card ι) L) :
    ∃ i j, x i - x j = L := by
  by_contra hc
  push Not at hc
  have hlt : ∀ i j, x i - x j < L := fun i j => lt_of_le_of_ne (h.1 i j) (hc i j)
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min x
  obtain ⟨i₁, hi₁⟩ := Finite.exists_max x
  obtain ⟨t, ht0, htL, ht⟩ := (h.add_const (-x i₀ + (L - (x i₁ - x i₀)) / 2)
    ).critical_of_all_interior fun i =>
      ⟨by linarith [hlt i₁ i₀, hi₀ i], by linarith [hlt i₁ i₀, hi₁ i]⟩
  have hn : (0 : ℝ) ≤ Fintype.card ι - 1 := by
    have : 1 ≤ Fintype.card ι := Fintype.card_pos
    have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast this
    linarith
  have := mul_le_mul_of_nonneg_left (exp_neg_mul_add_two_le ht0 htL.le) hn
  unfold CapBinds at hb
  linarith

/-!

## D. At most three energies

-/

/-- All levels of an optimal spectrum but at most one lie at the two ends. -/
lemma IsOptimalSpectrum.exists_exceptional [Nonempty ι] {L : ℝ} {x : ι → ℝ}
    (h : IsOptimalSpectrum L x) (hL : 0 < L) (hx : ∀ i, x i ∈ Set.Icc 0 L) {j : ι}
    (hj : x j = L) :
    ∃ i₁, ∀ i ≠ i₁, x i = 0 ∨ x i = L := by
  obtain ⟨s, hs1, hsV⟩ := exists_scale x
  have hcap := h.at_cap hL hx hj
  rw [← hsV] at hcap
  have hcap' := (abs_le_of_sq_le_sq' hcap (by linarith)).2
  have hlow : ∀ i, x i ≠ 0 → x i ≠ L → x i ∈ Set.Ioo 0 L ∧ x i - gibbsMean x = 1 - s := by
    intro i h0 h1
    have hi : x i ∈ Set.Ioo 0 L :=
      ⟨lt_of_le_of_ne (hx i).1 (Ne.symm h0), lt_of_le_of_ne (hx i).2 h1⟩
    exact ⟨hi, (h.interior_cases hx hi hsV).resolve_right (by linarith [hi.2])⟩
  by_cases hc : ∃ i₁, x i₁ ≠ 0 ∧ x i₁ ≠ L
  · obtain ⟨i₁, h0, h1⟩ := hc
    refine ⟨i₁, fun i hi => ?_⟩
    by_contra hcon
    push Not at hcon
    exact hi (h.interior_low_unique hx (hlow i hcon.1 hcon.2).1 (by linarith) hsV
      (hlow i hcon.1 hcon.2).2 (hlow i₁ h0 h1).2)
  · push Not at hc
    exact ⟨j, fun i _ => or_iff_not_imp_left.2 (hc i)⟩

/-- **Classification.** If the cap binds, all levels of an optimal spectrum but at most one lie
at the two ends of an interval of length `L`, and both ends are occupied. -/
lemma IsOptimalSpectrum.levels [Nontrivial ι] {L : ℝ} {x : ι → ℝ}
    (h : IsOptimalSpectrum L x) (hL : 0 < L) (hb : CapBinds (Fintype.card ι) L) :
    ∃ (a : ℝ) (i₀ i₁ j : ι), x i₀ = a ∧ x j = a + L ∧ x i₁ ∈ Set.Icc a (a + L) ∧
      ∀ i ≠ i₁, x i = a ∨ x i = a + L := by
  obtain ⟨j, i₀, hj⟩ := h.exists_width_eq hb
  have hx : ∀ i, x i + -x i₀ ∈ Set.Icc 0 L := fun i =>
    ⟨by linarith [h.1 j i], by linarith [h.1 i i₀]⟩
  obtain ⟨i₁, hi₁⟩ := (h.add_const (-x i₀)).exists_exceptional hL hx (j := j) (by linarith)
  refine ⟨x i₀, i₀, i₁, j, rfl, by linarith, ⟨by linarith [(hx i₁).1], by linarith [(hx i₁).2]⟩,
    fun i hi => ?_⟩
  exact (hi₁ i hi).imp (fun h => by linarith) fun h => by linarith

/-- If the cap binds, an optimal spectrum has at most three distinct energies. -/
lemma IsOptimalSpectrum.card_levels_le_three [Nontrivial ι] {L : ℝ} {x : ι → ℝ}
    (h : IsOptimalSpectrum L x) (hL : 0 < L) (hb : CapBinds (Fintype.card ι) L) :
    (Set.range x).ncard ≤ 3 := by
  obtain ⟨a, i₀, i₁, j, -, -, -, hi⟩ := h.levels hL hb
  have : Set.range x ⊆ (({a, a + L, x i₁} : Finset ℝ) : Set ℝ) := by
    rintro _ ⟨i, rfl⟩
    by_cases hii : i = i₁
    · simp [hii]
    · rcases hi i hii with h | h <;> simp [h]
  refine (Set.ncard_le_ncard this (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact Finset.card_le_three

/-!

## E. Reduction to three-level spectra

-/

/-- The variance of a spectrum with `k` levels at zero, one at `z` and `m` at `L`. -/
noncomputable def threeLevelVariance (k m z L : ℝ) : ℝ :=
  (z ^ 2 * exp (-z) + m * (L ^ 2 * exp (-L))) / (k + exp (-z) + m * exp (-L)) -
    ((z * exp (-z) + m * (L * exp (-L))) / (k + exp (-z) + m * exp (-L))) ^ 2

lemma sum_of_levels {x : ι → ℝ} {L : ℝ} {i₁ : ι}
    (h : ∀ i ≠ i₁, x i = 0 ∨ x i = L) :
    ∃ k m : ℕ, k + m + 1 = Fintype.card ι ∧
      ∀ g : ℝ → ℝ, ∑ i, g (x i) = k * g 0 + g (x i₁) + m * g L := by
  classical
  refine ⟨#{i ∈ univ.erase i₁ | x i = 0}, #{i ∈ univ.erase i₁ | ¬ x i = 0}, ?_, fun g => ?_⟩
  · rw [Finset.card_filter_add_card_filter_not, Finset.card_erase_add_one (mem_univ _), card_univ]
  · have h1 : ∑ i ∈ univ.erase i₁ with x i = 0, g (x i) = ∑ i ∈ univ.erase i₁ with x i = 0, g 0 :=
      Finset.sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]
    have h2 : ∑ i ∈ univ.erase i₁ with ¬ x i = 0, g (x i) =
        ∑ i ∈ univ.erase i₁ with ¬ x i = 0, g L := Finset.sum_congr rfl fun i hi => by
      rw [(h i (ne_of_mem_erase (mem_filter.1 hi).1)).resolve_left (mem_filter.1 hi).2]
    rw [← Finset.add_sum_erase _ _ (mem_univ i₁),
      ← Finset.sum_filter_add_sum_filter_not (univ.erase i₁) (fun i => x i = 0), h1, h2]
    simp only [sum_const, nsmul_eq_mul]
    ring

lemma gibbsVariance_of_sum [Nonempty ι] {x : ι → ℝ} {k m z L : ℝ}
    (h : ∀ g : ℝ → ℝ, ∑ i, g (x i) = k * g 0 + g z + m * g L) :
    gibbsVariance x = threeLevelVariance k m z L := by
  rw [gibbsVariance_eq_moments, h fun t => exp (-t), h fun t => t * exp (-t),
    h fun t => t ^ 2 * exp (-t), threeLevelVariance]
  simp

lemma exists_spectrum_of_counts {k m : ℕ} (hn : k + m + 1 = Fintype.card ι) (z L : ℝ) :
    ∃ x : ι → ℝ, (∀ i, x i = 0 ∨ x i = z ∨ x i = L) ∧
      ∀ g : ℝ → ℝ, ∑ i, g (x i) = k * g 0 + g z + m * g L := by
  have e : ι ≃ (Fin k ⊕ Fin m) ⊕ Unit := Fintype.equivOfCardEq (by simp [← hn])
  refine ⟨fun i => Sum.elim (Sum.elim (fun _ => 0) fun _ => L) (fun _ => z) (e i), fun i => ?_,
    fun g => ?_⟩
  · dsimp only
    rcases e i with (a | a) | a <;> simp
  · rw [e.sum_comp fun j => g (Sum.elim (Sum.elim (fun _ => 0) fun _ => L) (fun _ => z) j)]
    simp [Fintype.sum_sum_type]; ring

/-- The variances of all spectra of width at most `L`. -/
def energyCappedVariances (ι : Type*) [Fintype ι] (L : ℝ) : Set ℝ :=
  {V | ∃ x : ι → ℝ, (∀ i j, x i - x j ≤ L) ∧ gibbsVariance x = V}

/-- The variances of all spectra on `n` levels with energies `0`, `L` and at most one level in
between. -/
def threeLevelVariances (n : ℕ) (L : ℝ) : Set ℝ :=
  {V | ∃ k m : ℕ, ∃ z ∈ Set.Icc 0 L, k + m + 1 = n ∧ threeLevelVariance k m z L = V}

lemma threeLevelVariances_subset [Nonempty ι] {L : ℝ} (hL : 0 ≤ L) :
    threeLevelVariances (Fintype.card ι) L ⊆ energyCappedVariances ι L := by
  rintro _ ⟨k, m, z, hz, hn, rfl⟩
  obtain ⟨x, hx, hg⟩ := exists_spectrum_of_counts hn z L
  have hx' : ∀ i, x i ∈ Set.Icc 0 L := fun i => by
    rcases hx i with h | h | h <;> rw [h]
    exacts [⟨le_rfl, hL⟩, hz, ⟨hL, le_rfl⟩]
  exact ⟨x, fun i j => by linarith [(hx' i).2, (hx' j).1], gibbsVariance_of_sum hg⟩

/-- If the cap binds, the maximum over all spectra is the maximum over three-level spectra. -/
lemma isGreatest_iff_threeLevel [Nontrivial ι] {L : ℝ} (hL : 0 < L)
    (hb : CapBinds (Fintype.card ι) L) (B : ℝ) :
    IsGreatest (energyCappedVariances ι L) B ↔
      IsGreatest (threeLevelVariances (Fintype.card ι) L) B := by
  have hsub := threeLevelVariances_subset (ι := ι) hL.le
  obtain ⟨x, hx⟩ := exists_isOptimalSpectrum (ι := ι) hL.le
  have hmem : gibbsVariance x ∈ threeLevelVariances (Fintype.card ι) L := by
    obtain ⟨a, i₀, i₁, j, h0, hj, h1, hi⟩ := hx.levels hL hb
    obtain ⟨k, m, hn, hg⟩ := sum_of_levels (x := fun i => x i + -a) (L := L) (i₁ := i₁)
      fun i hii => (hi i hii).imp (fun h => by linarith) fun h => by linarith
    refine ⟨k, m, x i₁ + -a, ⟨by linarith [h1.1], by linarith [h1.2]⟩, hn, ?_⟩
    rw [← gibbsVariance_add_const x (-a)]
    exact (gibbsVariance_of_sum hg).symm
  have hup : gibbsVariance x ∈ upperBounds (energyCappedVariances ι L) := by
    rintro _ ⟨y, hy, rfl⟩
    exact hx.2 y hy
  have h1 : IsGreatest (energyCappedVariances ι L) (gibbsVariance x) := ⟨hsub hmem, hup⟩
  have h2 : IsGreatest (threeLevelVariances (Fintype.card ι) L) (gibbsVariance x) :=
    ⟨hmem, fun _ h => hup (hsub h)⟩
  exact ⟨fun h => h.unique h1 ▸ h2, fun h => h.unique h2 ▸ h1⟩

lemma threeLevelVariance_zero (k m L : ℝ) (h : k + 1 + m * exp (-L) ≠ 0) :
    threeLevelVariance k m 0 L = twoLevelVariance (k + 1) m L := by
  simp only [threeLevelVariance, twoLevelVariance, neg_zero, exp_zero]
  field_simp
  ring

lemma threeLevelVariance_self (k m L : ℝ) (h : k + (m + 1) * exp (-L) ≠ 0) :
    threeLevelVariance k m L L = twoLevelVariance k (m + 1) L := by
  have h' : k + exp (-L) + m * exp (-L) ≠ 0 := by convert h using 1; ring
  simp only [threeLevelVariance, twoLevelVariance]
  rw [show k + exp (-L) + m * exp (-L) = k + (m + 1) * exp (-L) by ring]
  field_simp
  ring

/-- Every two-level variance is attained by a spectrum of width at most `L`. -/
lemma twoLevelVariance_mem [Nonempty ι] {k m : ℕ} (hn : k + m = Fintype.card ι) {L : ℝ}
    (hL : 0 ≤ L) : twoLevelVariance k m L ∈ energyCappedVariances ι L := by
  apply threeLevelVariances_subset hL
  have hpos := exp_pos (-L)
  rcases k with _ | k
  · rcases m with _ | m
    · exact absurd hn (by have : 0 < Fintype.card ι := Fintype.card_pos; omega)
    · refine ⟨0, m, L, ⟨hL, le_rfl⟩, hn, ?_⟩
      rw [threeLevelVariance_self _ _ _ (by positivity)]; push_cast; rfl
  · refine ⟨k, m, 0, ⟨le_rfl, hL⟩, by omega, ?_⟩
    rw [threeLevelVariance_zero _ _ _ (by positivity)]; push_cast; rfl

end CanonicalEnsemble.BoundedSpectrum
