/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.StatisticalMechanics.CanonicalEnsemble.BoundedSpectrum.CapThreshold

/-!
# The maximal Gibbs variance under a width cap

The exact maximum of the Gibbs variance over spectra with a given number of levels and width cap.

## i. Overview

With two energies the only freedom left is the number `k` of ground levels. Two such spectra compare
through an exact product formula, so the best `k` moves up by one at an explicit threshold
`k * (k + 1) = m * (m + 1) * exp (- 2 * L)`. This gives the maximum for every number of levels when
the cap is at most `11.65`, and for every cap when there are at most `80000` levels. When the cap
does not bind, the maximum is the known uncapped one.

## ii. Key results

- `twoLevelVariance_eq_sq_div_four_iff` says when a two-level spectrum reaches `L ^ 2 / 4`.
- `twoLevelVariance_le_succ_iff` is the exact threshold between `k` and `k + 1` ground levels.
- `isGreatest_twoLevelVariance` is the maximum when the cap binds.
- `exists_isGreatest_of_not_capBinds` is the maximum when the cap does not bind.
- `exists_isGreatest_of_card_le` combines them for at most `80000` levels and any cap.

## iii. Table of contents

- A. Comparison of two-level spectra
- B. The maximum when the cap binds
- C. The maximum when the cap does not bind

## iv. References

* L. A. Correa, M. Mehboudi, G. Adesso and A. Sanpera, Individual quantum probes for optimal
  thermometry, Phys. Rev. Lett. 114, 220405 (2015), arXiv:1411.2437.
* D. Reeb and M. M. Wolf, Tight bound on relative entropy by entropy difference,
  arXiv:1304.0036, for the same maximal variance.
-/

@[expose] public section

namespace CanonicalEnsemble.BoundedSpectrum

open Real Finset Filter Topology

variable {ι : Type*} [Fintype ι]

/-!

## A. Comparison of two-level spectra

-/

/-- The exact difference of two two-level variances at the same cap. -/
lemma twoLevelVariance_sub (k m k' m' L : ℝ) (h : k + m * exp (-L) ≠ 0)
    (h' : k' + m' * exp (-L) ≠ 0) :
    twoLevelVariance k m L - twoLevelVariance k' m' L =
      L ^ 2 * exp (-L) * (m * k' - k * m') * (k * k' - m * m' * exp (-L) ^ 2) /
        ((k + m * exp (-L)) ^ 2 * (k' + m' * exp (-L)) ^ 2) := by
  simp only [twoLevelVariance]
  generalize exp (-L) = w at *
  rw [div_sub_div _ _ (pow_ne_zero 2 h) (pow_ne_zero 2 h')]
  congr 1
  ring

/-- A two-level spectrum reaches the ceiling exactly when its two energies carry equal weight. -/
lemma twoLevelVariance_eq_sq_div_four_iff {k m L : ℝ} (hL : L ≠ 0)
    (h : k + m * exp (-L) ≠ 0) :
    twoLevelVariance k m L = L ^ 2 / 4 ↔ k = m * exp (-L) := by
  have : L ^ 2 / 4 - twoLevelVariance k m L =
      L ^ 2 * (k - m * exp (-L)) ^ 2 / (4 * (k + m * exp (-L)) ^ 2) := by
    simp only [twoLevelVariance]
    generalize exp (-L) = w at *
    field_simp; ring
  constructor
  · intro h'
    rw [h', sub_self, eq_comm, div_eq_zero_iff] at this
    have := this.resolve_right (by positivity)
    have := (mul_eq_zero.1 this).resolve_left (by positivity)
    linarith [pow_eq_zero_iff two_ne_zero |>.1 this]
  · intro h'
    rw [show k - m * exp (-L) = 0 by linarith] at this
    simp at this; linarith

/-- The two threshold inequalities make `k` ground levels best among all two-level spectra. -/
lemma twoLevelVariance_le_of_thresholds {k m j l : ℕ} (hn : j + l = k + m) (h0 : 0 < k + m)
    {L : ℝ} (h1 : (m : ℝ) * (m - 1) * exp (-L) ^ 2 ≤ k * (k + 1))
    (h2 : (k : ℝ) * (k - 1) ≤ m * (m + 1) * exp (-L) ^ 2) :
    twoLevelVariance j l L ≤ twoLevelVariance k m L := by
  have hw := exp_pos (-L)
  have hZ : ∀ a b : ℕ, 0 < a + b → 0 < (a : ℝ) + b * exp (-L) := fun a b hab => by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have : 0 < b := by omega
      positivity
    · positivity
  rw [← sub_nonpos, twoLevelVariance_sub _ _ _ _ _ (hZ j l (by omega)).ne' (hZ k m h0).ne']
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  rw [mul_assoc]
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  have hnR : (j : ℝ) + l = k + m := by exact_mod_cast hn
  rcases lt_trichotomy j k with hjk | rfl | hjk
  · have a1 : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
    have a2 : (m : ℝ) + 1 ≤ l := by linarith
    apply mul_nonpos_of_nonneg_of_nonpos
    · nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) m]
    · have b1 : (j : ℝ) * k ≤ k * (k - 1) := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have b2 : (m : ℝ) * (m + 1) * exp (-L) ^ 2 ≤ l * m * exp (-L) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      linarith
  · have : (l : ℝ) = m := by linarith
    rw [this]; simp [mul_comm]
  · have a1 : (k : ℝ) + 1 ≤ j := by exact_mod_cast hjk
    have a2 : (l : ℝ) ≤ m - 1 := by linarith
    apply mul_nonpos_of_nonpos_of_nonneg
    · nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) m]
    · have b1 : (k : ℝ) * (k + 1) ≤ j * k := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have b2 : (l : ℝ) * m * exp (-L) ^ 2 ≤ m * (m - 1) * exp (-L) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      linarith

/-- **Exact threshold.** With `k + m + 1` levels, `k + 1` ground levels are at least as good as
`k` exactly when `k * (k + 1) ≤ m * (m + 1) * exp (- 2 * L)`. -/
lemma twoLevelVariance_le_succ_iff {k m : ℕ} {L : ℝ} (hL : L ≠ 0) :
    twoLevelVariance k (m + 1) L ≤ twoLevelVariance (k + 1) m L ↔
      (k : ℝ) * (k + 1) ≤ m * (m + 1) * exp (-L) ^ 2 := by
  have hw := exp_pos (-L)
  have hL2 : 0 < L ^ 2 := by positivity
  rw [← sub_nonpos, twoLevelVariance_sub _ _ _ _ _ (by positivity) (by positivity)]
  have hc : 0 < L ^ 2 * exp (-L) * (((m : ℝ) + 1) * (k + 1) - k * m) := by
    apply mul_pos (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) m]
  rw [div_le_iff₀ (by positivity), zero_mul]
  constructor
  · intro h
    nlinarith [nonpos_of_mul_nonpos_right h hc]
  · intro h
    exact mul_nonpos_of_nonneg_of_nonpos hc.le (by nlinarith)

/-- A number of ground levels satisfying both threshold inequalities exists. -/
lemma exists_best_count (n : ℕ) (hn : 0 < n) (L : ℝ) :
    ∃ k m : ℕ, 0 < k ∧ k + m = n ∧ (m : ℝ) * (m - 1) * exp (-L) ^ 2 ≤ k * (k + 1) ∧
      (k : ℝ) * (k - 1) ≤ m * (m + 1) * exp (-L) ^ 2 := by
  classical
  let P : ℕ → Prop := fun k => 0 < k ∧ k ≤ n ∧
    (k : ℝ) * (k - 1) ≤ ((n - k : ℕ) : ℝ) * ((n - k : ℕ) + 1) * exp (-L) ^ 2
  have hP1 : P 1 := ⟨one_pos, hn, by simp; positivity⟩
  have hs := Nat.findGreatest_spec (P := P) hn hP1
  set k := Nat.findGreatest P n
  refine ⟨k, n - k, hs.1, by omega, ?_, hs.2.2⟩
  rcases Nat.lt_or_ge k n with hkn | hkn
  · have hnot : ¬ P (k + 1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self k) hkn
    have : ¬ ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) - 1) ≤
        ((n - (k + 1) : ℕ) : ℝ) * ((n - (k + 1) : ℕ) + 1) * exp (-L) ^ 2 := fun h =>
      hnot ⟨Nat.succ_pos _, hkn, h⟩
    have e : ((n - k : ℕ) : ℝ) = ((n - (k + 1) : ℕ) : ℝ) + 1 := by
      rw [← Nat.cast_succ]; congr 1; omega
    rw [e]
    push Not at this
    push_cast at this ⊢
    nlinarith
  · rw [show n - k = 0 by omega]; simp; positivity

/-!

## B. The maximum when the cap binds

-/

/-- The variance of an optimal spectrum is a two-level variance unless a third energy appears. -/
lemma IsOptimalSpectrum.exists_value [Nontrivial ι] {L : ℝ} {x : ι → ℝ}
    (h : IsOptimalSpectrum L x) (hL : 0 < L) (hb : CapBinds (Fintype.card ι) L) :
    (∃ k m : ℕ, k + m = Fintype.card ι ∧ gibbsVariance x = twoLevelVariance k m L) ∨
      (11.65 < L ∧ (Set.range x).ncard = 3) := by
  obtain ⟨a, i₀, i₁, j, h0, hj, h1, hi⟩ := h.levels hL hb
  have hpos := exp_pos (-L)
  have hbox : ∀ i, x i + -a ∈ Set.Icc 0 L := fun i => by
    by_cases hii : i = i₁
    · subst hii; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    · rcases hi i hii with h | h <;> rw [h] <;> constructor <;> linarith
  obtain ⟨k, m, hn, hg⟩ := sum_of_levels (x := fun i => x i + -a) (L := L) (i₁ := i₁)
      fun i hii => (hi i hii).imp (fun h => by linarith) fun h => by linarith
  have hV := gibbsVariance_of_sum hg
  rw [gibbsVariance_add_const] at hV
  by_cases hz0 : x i₁ = a
  · left
    refine ⟨k + 1, m, by omega, ?_⟩
    rw [hV, hz0, add_neg_cancel, threeLevelVariance_zero _ _ _ (by positivity)]
    push_cast; rfl
  by_cases hzL : x i₁ = a + L
  · left
    refine ⟨k, m + 1, by omega, ?_⟩
    rw [hV, hzL, show a + L + -a = L by ring, threeLevelVariance_self _ _ _ (by positivity)]
    push_cast; rfl
  · right
    have h2 : x i₁ + -a ∈ Set.Ioo 0 L :=
      ⟨by linarith [lt_of_le_of_ne h1.1 (Ne.symm hz0)], by linarith [lt_of_le_of_ne h1.2 hzL]⟩
    refine ⟨?_, ?_⟩
    · exact (h.add_const (-a)).cap_lt hL hbox (i₀ := i₀) (j := j) (by linarith) (by linarith) h2
        fun i hii => (hi i hii).imp (fun h => by linarith) fun h => by linarith
    · have : Set.range x = (({a, x i₁, a + L} : Finset ℝ) : Set ℝ) := by
        apply Set.Subset.antisymm
        · rintro _ ⟨i, rfl⟩
          by_cases hii : i = i₁
          · simp [hii]
          · rcases hi i hii with h | h <;> simp [h]
        · intro y hy
          simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
          rcases hy with rfl | rfl | rfl
          exacts [⟨i₀, h0⟩, ⟨i₁, rfl⟩, ⟨j, hj⟩]
      rw [this, Set.ncard_coe_finset, Finset.card_eq_three]
      exact ⟨a, x i₁, a + L, Ne.symm hz0, by linarith, hzL, rfl⟩

/-- With at most `80000` levels a binding cap is at most `11.65`. -/
lemma cap_le_of_card_le {n : ℕ} {L : ℝ} (hn : n ≤ 80000) (hb : CapBinds n L) : L ≤ 11.65 := by
  by_contra hL
  push Not at hL
  unfold CapBinds at hb
  have h1 : (114000 : ℝ) ≤ exp 11.65 := by
    rw [show (11.65 : ℝ) = (11 : ℕ) * 1 + 0.65 by norm_num, exp_add, Real.exp_natCast_mul]
    have c1 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 11
    have c2 := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 0.65 by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at c2
    calc (114000 : ℝ) ≤ 2.7182818283 ^ 11 * 1.907 := by norm_num
      _ ≤ _ := mul_le_mul c1 (le_trans (by norm_num) c2) (by norm_num) (by positivity)
  have h2 : exp (-11.65 : ℝ) ≤ 1 / 114000 := by
    rw [exp_neg, one_div]; exact inv_anti₀ (by norm_num) h1
  have h3 := exp_neg_mul_add_two_le (t := 11.65) (by norm_num) hL.le
  have h4 : (n : ℝ) ≤ 80000 := by exact_mod_cast hn
  have h5 : exp (-L) * (L + 2) ≤ 13.65 / 114000 := by
    refine h3.trans ?_
    norm_num at h2 ⊢
    linarith
  have h6 : 0 < exp (-L) * (L + 2) := mul_pos (exp_pos _) (by linarith)
  have h7 : (n - 1 : ℝ) * (exp (-L) * (L + 2)) ≤ 79999 * (exp (-L) * (L + 2)) :=
    mul_le_mul_of_nonneg_right (by linarith) h6.le
  rw [mul_assoc] at hb
  norm_num at *
  linarith

/-- **Sharp bound.** If the cap binds, and either there are at most `80000` levels or the cap is
at most `11.65`, the maximal variance is that of the best two-level spectrum. -/
lemma isGreatest_twoLevelVariance [Nontrivial ι] {L : ℝ} (hL : 0 < L)
    (hb : CapBinds (Fintype.card ι) L) (hsmall : Fintype.card ι ≤ 80000 ∨ L ≤ 11.65)
    {k m : ℕ} (hn : k + m = Fintype.card ι)
    (h1 : (m : ℝ) * (m - 1) * exp (-L) ^ 2 ≤ k * (k + 1))
    (h2 : (k : ℝ) * (k - 1) ≤ m * (m + 1) * exp (-L) ^ 2) :
    IsGreatest (energyCappedVariances ι L) (twoLevelVariance k m L) := by
  refine ⟨twoLevelVariance_mem hn hL.le, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hx⟩ := exists_isOptimalSpectrum (ι := ι) hL.le
  refine (hx.2 y hy).trans ?_
  have hL' : L ≤ 11.65 := hsmall.elim (fun h => cap_le_of_card_le h hb) id
  rcases hx.exists_value hL hb with ⟨j, l, hjl, hV⟩ | ⟨h, -⟩
  · rw [hV]
    exact twoLevelVariance_le_of_thresholds (hjl.trans hn.symm)
      (by rw [hn]; exact Fintype.card_pos) h1 h2
  · linarith

/-!

## C. The maximum when the cap does not bind

-/

lemma twoLevelVariance_critical {m t : ℝ} (ht : 0 < t) (h : m * exp (-t) * (t + 2) = t - 2) :
    twoLevelVariance 1 m t = t ^ 2 / 4 - 1 := by
  have h1 : m * exp (-t) = (t - 2) / (t + 2) := by field_simp; linarith
  rw [twoLevelVariance, h1]
  have : 1 + (t - 2) / (t + 2) = 2 * t / (t + 2) := by field_simp; ring
  rw [this]; field_simp; ring

/-- If the cap does not bind, the maximal variance is the uncapped value `t ^ 2 / 4 - 1`. -/
lemma exists_isGreatest_of_not_capBinds [Nontrivial ι] {L : ℝ} (hL : 0 < L)
    (hb : ¬ CapBinds (Fintype.card ι) L) :
    ∃ t, 2 < t ∧ t < L ∧ (Fintype.card ι - 1 : ℝ) * exp (-t) * (t + 2) = t - 2 ∧
      IsGreatest (energyCappedVariances ι L) (t ^ 2 / 4 - 1) := by
  have hn : (0 : ℝ) < Fintype.card ι - 1 := by
    have : 1 < Fintype.card ι := Fintype.one_lt_card
    have : (1 : ℝ) < Fintype.card ι := by exact_mod_cast this
    linarith
  unfold CapBinds at hb
  push Not at hb
  have hL2 : 2 < L := by
    have : 0 < (Fintype.card ι - 1 : ℝ) * exp (-L) * (L + 2) := by positivity
    linarith
  obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc hL2.le
    (f := fun t => t - 2 - (Fintype.card ι - 1 : ℝ) * exp (-t) * (t + 2)) (by fun_prop)
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by
      have : 0 < (Fintype.card ι - 1 : ℝ) * exp (-2) * (2 + 2) := by positivity
      linarith, by linarith⟩)
  have hcrit : (Fintype.card ι - 1 : ℝ) * exp (-t) * (t + 2) = t - 2 := by
    simp only at hteq; linarith
  have ht2 : 2 < t := by
    have : 0 < (Fintype.card ι - 1 : ℝ) * exp (-t) * (t + 2) := by
      have := ht.1; positivity
    linarith
  have htL : t < L := lt_of_le_of_ne ht.2 (by rintro rfl; linarith)
  refine ⟨t, ht2, htL, hcrit, ?_, ?_⟩
  · obtain ⟨c, hc⟩ : ∃ c, Fintype.card ι = 1 + c := ⟨Fintype.card ι - 1, by
      have : 0 < Fintype.card ι := Fintype.card_pos
      omega⟩
    obtain ⟨x, hx, hV⟩ := twoLevelVariance_mem hc.symm (by linarith : (0:ℝ) ≤ t)
    refine ⟨x, fun i j => (hx i j).trans htL.le, ?_⟩
    rw [hV, Nat.cast_one]
    apply twoLevelVariance_critical (by linarith)
    rw [hc] at hcrit; push_cast at hcrit
    rw [← hcrit]; ring
  · rintro _ ⟨x, -, rfl⟩
    exact gibbsVariance_le_uncapped x t ht2.le hcrit.le

/-- **Complete solution up to `80000` levels.** For every cap the maximal variance is either the
uncapped value or that of the best two-level spectrum. -/
lemma exists_isGreatest_of_card_le [Nontrivial ι] {L : ℝ} (hL : 0 < L)
    (hn : Fintype.card ι ≤ 80000) :
    (∃ t, 2 < t ∧ t < L ∧ (Fintype.card ι - 1 : ℝ) * exp (-t) * (t + 2) = t - 2 ∧
      IsGreatest (energyCappedVariances ι L) (t ^ 2 / 4 - 1)) ∨
    ∃ k m : ℕ, 0 < k ∧ k + m = Fintype.card ι ∧
      (m : ℝ) * (m - 1) * exp (-L) ^ 2 ≤ k * (k + 1) ∧
      (k : ℝ) * (k - 1) ≤ m * (m + 1) * exp (-L) ^ 2 ∧
      IsGreatest (energyCappedVariances ι L) (twoLevelVariance k m L) := by
  by_cases hb : CapBinds (Fintype.card ι) L
  · obtain ⟨k, m, hk, hkm, h1, h2⟩ := exists_best_count _ (Fintype.card_pos (α := ι)) L
    exact Or.inr ⟨k, m, hk, hkm, h1, h2, isGreatest_twoLevelVariance hL hb (Or.inl hn) hkm h1 h2⟩
  · exact Or.inl (exists_isGreatest_of_not_capBinds hL hb)

end CanonicalEnsemble.BoundedSpectrum
