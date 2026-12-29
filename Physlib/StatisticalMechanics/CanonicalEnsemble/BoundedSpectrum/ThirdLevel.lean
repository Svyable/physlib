/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.StatisticalMechanics.CanonicalEnsemble.BoundedSpectrum.Staircase

/-!
# Optimal spectra with a third energy

For every width cap from `11.66` on, some number of levels forces a third energy.

## i. Overview

Two energies are not always enough. If the best two-level spectrum is cold, in the sense that
`2 * (k + M) < L * (k - M)` with `M` the weight at the cap, then raising a single ground level
improves it. This happens just past the threshold between one and two ground levels as soon as
the cap is at least `11.66`. Every optimal spectrum then has exactly three energies.

## ii. Key results

- `twoLevelVariance_lt_of_cold` shows that a cold two-level spectrum is never optimal.
- `IsOptimalSpectrum.ncard_eq_three` gives a criterion for exactly three energies.
- `exists_card_ncard_eq_three` applies it for every cap from `11.66` on.
- `ncard_eq_three_of_card_231000` is an explicit case.

## iii. Table of contents

- A. Cold two-level spectra are not optimal
- B. Spectra with exactly three energies

## iv. References

* None.
-/

@[expose] public section

namespace CanonicalEnsemble.BoundedSpectrum

open Real Finset Filter Topology

variable {ι : Type*} [Fintype ι]

/-!

## A. Cold two-level spectra are not optimal

-/

/-- If `2 * (k + M) < L * (k - M)`, where `M = m * exp (- L)`, then a two-level spectrum with `k`
ground levels is not optimal. -/
lemma twoLevelVariance_lt_of_cold [Nonempty ι] {L : ℝ} (hL : 0 < L) {k m : ℕ} (hk : 0 < k)
    (hm : 0 < m) (hn : k + m = Fintype.card ι)
    (hcold : 2 * (k + m * exp (-L)) < L * (k - m * exp (-L)))
    {x : ι → ℝ} (hx : IsOptimalSpectrum L x) : twoLevelVariance k m L < gibbsVariance x := by
  obtain ⟨y, hy01, hg⟩ := exists_spectrum_of_counts (ι := ι) (k := k - 1) (m := m)
    (by omega) 0 L
  have hy : ∀ i, y i ∈ Set.Icc 0 L := fun i => by
    rcases hy01 i with h | h | h <;> rw [h]
    exacts [⟨le_rfl, hL.le⟩, ⟨le_rfl, hL.le⟩, ⟨hL.le, le_rfl⟩]
  have hw := exp_pos (-L)
  have hkR : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hZ : (k : ℝ) + m * exp (-L) ≠ 0 := by positivity
  have hV : gibbsVariance y = twoLevelVariance k m L := by
    rw [gibbsVariance_of_sum hg, hkR, threeLevelVariance_zero _ _ _ (by simpa using hZ),
      sub_add_cancel]
  have hle : gibbsVariance y ≤ gibbsVariance x := hx.le_of_mem hy
  refine lt_of_le_of_ne (hV ▸ hle) fun heq => ?_
  have hopt : IsOptimalSpectrum L y :=
    ⟨fun i j => by linarith [(hy i).2, (hy j).1], fun u hu => by rw [hV, heq]; exact hx.2 u hu⟩
  obtain ⟨i, hi⟩ : ∃ i, y i = 0 := by
    by_contra hc
    push Not at hc
    have := hg fun t => if t = 0 then 1 else 0
    simp [hc, hL.ne', hkR] at this
    linarith
  have h1 := hopt.at_ground hL hy hi
  have hmean : gibbsMean y = L * (m * exp (-L)) / (k + m * exp (-L)) := by
    have a1 := hg fun t => exp (-t) * t
    have a2 := hg fun t => exp (-t)
    rw [gibbsMean, gibbsZ, a1, a2, hkR]
    simp only [neg_zero, exp_zero]
    congr 1 <;> ring
  rw [hV, hmean, twoLevelVariance] at h1
  have hM : 0 < m * exp (-L) := by positivity
  generalize (m : ℝ) * exp (-L) = M at *
  have h2 : L ^ 2 * (k * M) ≤ L ^ 2 * M ^ 2 + 2 * L * M * (k + M) := by
    have h3 : 1 + L ^ 2 * (k * M) / (k + M) ^ 2 ≤
        1 + (L ^ 2 * M ^ 2 + 2 * L * M * (k + M)) / (k + M) ^ 2 := by
      convert h1 using 1; field_simp; ring
    exact (div_le_div_iff_of_pos_right (c := (k + M) ^ 2) (by positivity)).1 (by linarith)
  have h5 : 0 < L * M := by positivity
  nlinarith

/-!

## B. Spectra with exactly three energies

-/

/-- If the best two-level spectrum is cold, every optimal spectrum has exactly three energies. -/
lemma IsOptimalSpectrum.ncard_eq_three [Nontrivial ι] {L : ℝ} (hL : 0 < L)
    (hb : CapBinds (Fintype.card ι) L) {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hn : k + m = Fintype.card ι)
    (h1 : (m : ℝ) * (m - 1) * exp (-L) ^ 2 ≤ k * (k + 1))
    (h2 : (k : ℝ) * (k - 1) ≤ m * (m + 1) * exp (-L) ^ 2)
    (hcold : 2 * (k + m * exp (-L)) < L * (k - m * exp (-L)))
    {x : ι → ℝ} (hx : IsOptimalSpectrum L x) : (Set.range x).ncard = 3 := by
  rcases hx.exists_value hL hb with ⟨j, l, hjl, hV⟩ | ⟨-, h⟩
  · have a := twoLevelVariance_lt_of_cold hL hk hm hn hcold hx
    have b := twoLevelVariance_le_of_thresholds (hjl.trans hn.symm) (by omega) h1 h2
    linarith
  · exact h

lemma ncard_eq_three_of_window [Nontrivial ι] {L : ℝ} (hL : 2 < L) {m : ℕ}
    (hn : 2 + m = Fintype.card ι) (hlo : 2 ≤ (m * exp (-L)) ^ 2)
    (hhi : m * exp (-L) * (L + 2) < 2 * (L - 2)) {x : ι → ℝ} (hx : IsOptimalSpectrum L x) :
    (Set.range x).ncard = 3 := by
  have hw := exp_pos (-L)
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hlo)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hM : 0 < m * exp (-L) := by positivity
  have hM1 : 1 ≤ m * exp (-L) := by nlinarith
  have hM2 : m * exp (-L) < 2 := by nlinarith
  refine hx.ncard_eq_three (by linarith) ?_ two_pos hm0 hn ?_ ?_ ?_
  · unfold CapBinds
    rw [← hn]; push_cast
    have : L + 2 ≤ m * exp (-L) * (L + 2) := by nlinarith
    nlinarith [mul_pos hw (by linarith : 0 < L + 2)]
  · push_cast
    nlinarith [mul_pos hmR (pow_pos hw 2)]
  · push_cast
    nlinarith [mul_pos hmR (pow_pos hw 2)]
  · push_cast
    nlinarith

/-- **A third energy is forced.** For every cap from `11.66` on there is a number of levels for
which every optimal spectrum has exactly three energies. -/
lemma exists_card_ncard_eq_three {L : ℝ} (hL : 11.66 ≤ L) :
    ∃ n : ℕ, 2 ≤ n ∧ ∀ x : Fin n → ℝ, IsOptimalSpectrum L x → (Set.range x).ncard = 3 := by
  set m := ⌈1.41425 * exp L⌉₊ with hm
  have hE : exp L * exp (-L) = 1 := by rw [← exp_add]; simp
  have hw := exp_pos (-L)
  have hw2 : exp (-L) ≤ 1 / 100000 := by
    have h2 : (100000 : ℝ) ≤ exp L := by
      refine le_trans ?_ (exp_le_exp.2 hL)
      rw [show (11.66 : ℝ) = (11 : ℕ) * 1 + 0.66 by norm_num, exp_add, Real.exp_natCast_mul]
      have c1 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 11
      have c2 := Real.quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 0.66 by norm_num)
      calc (100000 : ℝ) ≤ 2.7182818283 ^ 11 * (1 + 0.66 + 0.66 ^ 2 / 2) := by norm_num
        _ ≤ _ := mul_le_mul c1 c2 (by norm_num) (by positivity)
    rw [exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h2
  have h1 : 1.41425 * exp L ≤ m := Nat.le_ceil _
  have h2 : (m : ℝ) < 1.41425 * exp L + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨2 + m, by omega, fun x hx => ?_⟩
  have : Nontrivial (Fin (2 + m)) := Fin.nontrivial_iff_two_le.2 (by omega)
  have a1 : 1.41425 ≤ m * exp (-L) := by nlinarith
  have a2 : m * exp (-L) ≤ 1.41426 := by
    have := mul_lt_mul_of_pos_right h2 hw
    have e : (1.41425 * exp L + 1) * exp (-L) = 1.41425 + exp (-L) := by
      rw [add_mul, mul_assoc, hE]; ring
    norm_num at *
    linarith
  refine ncard_eq_three_of_window (by linarith) (by simp)
    (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) a1 2)) ?_ hx
  nlinarith

/-- With `231000` levels and cap `12`, every optimal spectrum has exactly three energies. -/
lemma ncard_eq_three_of_card_231000 (x : Fin 231000 → ℝ) (hx : IsOptimalSpectrum 12 x) :
    (Set.range x).ncard = 3 := by
  have h1 : exp 12 < 162755 := by
    rw [show (12 : ℝ) = (12 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
    calc _ < (2.7182818286 : ℝ) ^ 12 :=
          pow_lt_pow_left₀ Real.exp_one_lt_d9 (exp_pos _).le (by norm_num)
      _ < _ := by norm_num
  have h2 : 162754 < exp 12 := by
    rw [show (12 : ℝ) = (12 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
    calc _ < (2.7182818283 : ℝ) ^ 12 := by norm_num
      _ < _ := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
  have hE : exp (12:ℝ) * exp (-12) = 1 := by rw [← exp_add]; simp
  have hw := exp_pos (-12)
  have : Nontrivial (Fin 231000) := Fin.nontrivial_iff_two_le.2 (by norm_num)
  refine ncard_eq_three_of_window (by norm_num) (m := 230998) (by simp) ?_ ?_ hx
  · have : (1.4192 : ℝ) ≤ (230998 : ℕ) * exp (-12) := by push_cast; nlinarith
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) this 2)
  · push_cast; nlinarith

end CanonicalEnsemble.BoundedSpectrum
