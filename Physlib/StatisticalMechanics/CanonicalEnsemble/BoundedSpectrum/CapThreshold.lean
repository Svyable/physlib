/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.StatisticalMechanics.CanonicalEnsemble.BoundedSpectrum.Optimizer
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Two energies suffice below a universal cap

For caps up to `11.65`, a spectrum of maximal Gibbs variance has only two energies, for any number
of levels.

## i. Overview

An optimal spectrum can hold one level strictly between its two ends. This file shows that this
needs a cap above `11.65`, whatever the number of levels.

Write `z` for the middle level and `a + b` for its distance to the cap, where `a` is its distance to
the mean. Stationarity balances the weight at the cap against the rest. The second order
condition bounds the weight of the other levels by that of the middle one. Comparison with the
spectrum whose middle level is moved to the cap improves this bound by a factor close to two, up to
terms of order `exp (- (a + b))`. With a factor `κ` the balance gives
`κ * (3 + 2 * √2) ≤ a + b`, so that the threshold is close to `6 + 4 * √2 = 11.6568...`. The
file `ThirdLevel` shows that the bound fails from `11.66` on.

## ii. Key results

- `IsOptimalSpectrum.replace_level` is the constraint from replacing one level.
- `IsOptimalSpectrum.eight_lt` shows that a middle level needs variance above `8`.
- `IsOptimalSpectrum.cap_lt` shows that a middle level needs a cap above `11.65`.
- `IsOptimalSpectrum.two_levels_of_cap_le` is the resulting two-energy statement.

## iii. Table of contents

- A. Constraints from a middle level
- B. The threshold

## iv. References

* None.
-/

@[expose] public section

namespace CanonicalEnsemble.BoundedSpectrum

open Real Finset Filter Topology

variable {ι : Type*} [Fintype ι]

/-!

## A. Constraints from a middle level

-/

/-- No replacement of a single level improves an optimal spectrum. -/
lemma IsOptimalSpectrum.replace_level [Nonempty ι] {L : ℝ} {x : ι → ℝ}
    (h : IsOptimalSpectrum L x) (hx : ∀ i, x i ∈ Set.Icc 0 L) (i : ι) {t : ℝ}
    (ht : t ∈ Set.Icc 0 L) :
    (gibbsZ x - exp (-x i) + exp (-t)) *
        (phi (gibbsMean x) (gibbsVariance x) t - phi (gibbsMean x) (gibbsVariance x) (x i)) ≤
      (psi (gibbsMean x) t - psi (gibbsMean x) (x i)) ^ 2 := by
  classical
  have hsum : ∀ g : ℝ → ℝ, ∑ j, g (Function.update x i t j) = ∑ j, g (x j) - g (x i) + g t := by
    intro g
    rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase univ (fun j => g (x j))
      (mem_univ i), Finset.sum_congr rfl (g := fun j => g (x j)) fun j hj => by
        rw [Function.update_of_ne (ne_of_mem_erase hj)]]
    simp; ring
  have hle : gibbsVariance (Function.update x i t) ≤ gibbsVariance x := h.le_of_mem fun j => by
    by_cases hj : j = i
    · subst hj; simpa using ht
    · rw [Function.update_of_ne hj]; exact hx j
  have hid := exchange_identity x (Function.update x i t)
  have hneg : gibbsZ (Function.update x i t) ^ 2 *
      (gibbsVariance (Function.update x i t) - gibbsVariance x) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
  rw [← hid, hsum, hsum, sum_phi_self, sum_psi_self, gibbsZ, hsum fun t => exp (-t)] at hneg
  simp only [zero_sub, neg_add_eq_sub] at hneg
  exact sub_nonpos.1 hneg

/-- A level strictly between the two ends needs variance above `8`. -/
lemma IsOptimalSpectrum.eight_lt [Nonempty ι] {L : ℝ} {x : ι → ℝ}
    (h : IsOptimalSpectrum L x) (hL : 0 < L) (hx : ∀ i, x i ∈ Set.Icc 0 L) {i₀ i₁ j : ι}
    (h0 : x i₀ = 0) (hj : x j = L) (h1 : x i₁ ∈ Set.Ioo 0 L) : 8 < gibbsVariance x := by
  classical
  obtain ⟨s, hs1, hsV⟩ := exists_scale x
  have hcap := h.at_cap hL hx hj
  rw [← hsV] at hcap
  have hcap' := (abs_le_of_sq_le_sq' hcap (by linarith)).2
  have hlow : x i₁ - gibbsMean x = 1 - s :=
    (h.interior_cases hx h1 hsV).resolve_right (by linarith [h1.2])
  have hZ := h.interior_low hx h1 (by linarith) hsV hlow
  have hZ0 := gibbsZ_pos x
  have hsum : ∑ i, exp (-x i) * (1 + s - (x i - gibbsMean x)) = gibbsZ x * (1 + s) := by
    simp_rw [mul_sub (exp _) (1 + s), sum_sub_distrib, sum_exp_mul_sub_gibbsMean, ← sum_mul]
    rw [sub_zero, gibbsZ]
  have hne : i₀ ≠ i₁ := by rintro rfl; linarith [h1.1]
  have hle : ∑ i ∈ {i₀, i₁}, exp (-x i) * (1 + s - (x i - gibbsMean x)) ≤ gibbsZ x * (1 + s) := by
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
      mul_nonneg (exp_pos _).le (by linarith [(hx i).2])
  rw [Finset.sum_pair hne, hlow, h0, neg_zero, exp_zero] at hle
  have he : exp (-x i₁) < 1 := by simpa using h1.1
  have he0 := exp_pos (-x i₁)
  have h3 : 3 < s := by
    have a1 : 4 * (exp (-x i₁) * s) < gibbsZ x * (1 + s) := by nlinarith [h1.1]
    have a2 : gibbsZ x * 4 < gibbsZ x * (1 + s) := by linarith
    linarith [lt_of_mul_lt_mul_left a2 hZ0.le]
  nlinarith

lemma exists_counts_of_ends {x : ι → ℝ} {L : ℝ} (hL : 0 < L) {i₀ i₁ j : ι} (h0 : x i₀ = 0)
    (hj : x j = L) (h1 : x i₁ ∈ Set.Ioo 0 L) (hlev : ∀ i ≠ i₁, x i = 0 ∨ x i = L) :
    ∃ k m : ℕ, (1 : ℝ) ≤ k ∧ (1 : ℝ) ≤ m ∧
      ∀ g : ℝ → ℝ, ∑ i, g (x i) = k * g 0 + g (x i₁) + m * g L := by
  classical
  obtain ⟨k, m, -, hg⟩ := sum_of_levels hlev
  refine ⟨k, m, ?_, ?_, hg⟩
  · have := hg fun t => if t = 0 then 1 else 0
    have h2 : (1 : ℝ) ≤ ∑ i, if x i = 0 then 1 else 0 := by
      calc (1 : ℝ) = if x i₀ = 0 then 1 else 0 := by simp [h0]
        _ ≤ _ := Finset.single_le_sum (f := fun i => if x i = 0 then (1 : ℝ) else 0)
          (fun i _ => by positivity) (mem_univ i₀)
    simp only [h1.1.ne', hL.ne', ite_true, ite_false] at this
    linarith
  · have := hg fun t => if t = L then 1 else 0
    have h2 : (1 : ℝ) ≤ ∑ i, if x i = L then 1 else 0 := by
      calc (1 : ℝ) = if x j = L then 1 else 0 := by simp [hj]
        _ ≤ _ := Finset.single_le_sum (f := fun i => if x i = L then (1 : ℝ) else 0)
          (fun i _ => by positivity) (mem_univ j)
    simp only [h1.2.ne, hL.ne, ite_true, ite_false] at this
    linarith

/-- The constraints on an optimal spectrum with a level strictly between its ends. Here `k` is the
number of ground levels, `M` the weight at the cap, `a` the distance from the middle level to the
mean and `b` the distance from the mean to the cap. -/
lemma IsOptimalSpectrum.third_level_constraints [Nonempty ι] {L : ℝ} {x : ι → ℝ}
    (h : IsOptimalSpectrum L x) (hL : 0 < L) (hx : ∀ i, x i ∈ Set.Icc 0 L) {i₀ i₁ j : ι}
    (h0 : x i₀ = 0) (hj : x j = L) (h1 : x i₁ ∈ Set.Ioo 0 L)
    (hlev : ∀ i ≠ i₁, x i = 0 ∨ x i = L) :
    ∃ k M a b : ℝ, 1 ≤ k ∧ 0 < M ∧ 2 < a ∧ a + b + x i₁ = L ∧
      k * (x i₁ + a) + exp (-x i₁) * a = M * b ∧ k + M ≤ exp (-x i₁) * a ∧
      (k + M + exp (-L)) * (exp (-L) * (b ^ 2 - a ^ 2 - 2 * a) + 2 * exp (-x i₁) * a) ≤
        (exp (-L) * b + exp (-x i₁) * a) ^ 2 := by
  have h8 := h.eight_lt hL hx h0 hj h1
  obtain ⟨s, hs1, hsV⟩ := exists_scale x
  have hcap := h.at_cap hL hx hj
  rw [← hsV, hj] at hcap
  have hcap' := (abs_le_of_sq_le_sq' hcap (by linarith)).2
  have hlow : x i₁ - gibbsMean x = 1 - s :=
    (h.interior_cases hx h1 hsV).resolve_right (by linarith [h1.2])
  have hZ := h.interior_low hx h1 (by linarith) hsV hlow
  have hrep := h.replace_level hx i₁ (t := L) ⟨hL.le, le_rfl⟩
  obtain ⟨k, m, hk, hm, hg⟩ := exists_counts_of_ends hL h0 hj h1 hlev
  have hZeq : gibbsZ x = k + exp (-x i₁) + m * exp (-L) := by
    simpa [gibbsZ] using hg fun t => exp (-t)
  have hmean := hg (psi (gibbsMean x))
  rw [sum_psi_self] at hmean
  simp only [psi, neg_zero, exp_zero] at hmean
  rw [phi, phi, psi, psi, hlow, show gibbsVariance x = s ^ 2 - 1 by linarith, hZeq] at hrep
  have hμ : gibbsMean x = x i₁ + (s - 1) := by linarith
  rw [hμ] at hrep hmean
  refine ⟨k, m * exp (-L), s - 1, L - (x i₁ + (s - 1)), hk, ?_, by nlinarith, by ring, ?_, ?_, ?_⟩
  · have := exp_pos (-L); positivity
  · linear_combination hmean
  · linarith
  · convert hrep using 1 <;> ring

/-!

## B. The threshold

-/

/-- If the weight away from the middle level is at most `1 / κ` times its second order bound, then
the distance from the middle level to the cap is at least `κ * (3 + 2 * √2)`, rounded down. -/
lemma gap_lower_bound {κ k M a b z L u : ℝ} (hκ : 0 < κ) (hk : 1 ≤ k) (hM : 0 < M) (ha : 0 < a)
    (hz : 0 ≤ z) (hu : u ≤ 1) (hL : a + b + z = L)
    (hmean : k * (z + a) + u * a = M * b) (hP : κ * (k + M) ≤ u * a) :
    5.828 * κ ≤ a + b := by
  have h1 : k * (z + a + κ) ≤ M * (b - κ) := by linarith
  have hbκ : 0 < b - κ := by
    have : 0 < k * (z + a + κ) := by positivity
    exact pos_of_mul_pos_right (this.trans_le h1) hM.le
  have h2 : k * L ≤ (k + M) * (b - κ) := by rw [← hL]; linarith
  have h3 : κ * L ≤ a * (b - κ) := by
    calc κ * L ≤ κ * (k * L) := by
          apply mul_le_mul_of_nonneg_left _ hκ.le
          nlinarith
      _ ≤ κ * ((k + M) * (b - κ)) := mul_le_mul_of_nonneg_left h2 hκ.le
      _ = κ * (k + M) * (b - κ) := by ring
      _ ≤ u * a * (b - κ) := mul_le_mul_of_nonneg_right hP hbκ.le
      _ ≤ 1 * a * (b - κ) := by gcongr
      _ = _ := by ring
  have h4 : 4 * κ * (a + b) ≤ (a + b - κ) ^ 2 := by
    nlinarith [sq_nonneg (a - (b - κ)), mul_nonneg hκ.le hz]
  by_contra hc
  push Not at hc
  nlinarith [mul_pos (by linarith : 0 < a + b - κ) (sub_pos.2 hc), mul_pos hκ (sub_pos.2 hc)]

lemma exp_neg_mul_add_one_le {G g : ℝ} (hG : 0 ≤ G) (h : G ≤ g) :
    exp (-g) * (g + 1) ≤ exp (-G) * (G + 1) := by
  have h1 := Real.add_one_le_exp (g - G)
  have h2 : exp (-G) = exp (-g) * exp (g - G) := by rw [← exp_add]; ring_nf
  rw [h2, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (exp_pos _).le

/-- Moving the middle level to the cap improves the second order bound by a factor close to two. -/
lemma weight_bound {P a b g u w r ρ : ℝ} (ha : 2 ≤ a) (hb : 0 ≤ b) (hg : a + b = g)
    (hu : 0 < u) (hr : 0 < r) (hw : w = u * r) (hP : 0 < P) (hρ : r * (g + 1) ≤ ρ) (hρ1 : ρ < 1)
    (h : (P + w) * (w * (b ^ 2 - a ^ 2 - 2 * a) + 2 * u * a) ≤ (w * b + u * a) ^ 2) :
    2 * (1 - ρ) * P ≤ u * a * (1 + ρ / 2) ^ 2 := by
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by subst hg; positivity) hρ
  have e1 : w * (b ^ 2 - a ^ 2 - 2 * a) + 2 * u * a =
      u * (2 * a + r * (b ^ 2 - a ^ 2 - 2 * a)) := by rw [hw]; ring
  have e2 : (w * b + u * a) ^ 2 = u * (u * (a + r * b) ^ 2) := by rw [hw]; ring
  rw [e1, e2, mul_left_comm] at h
  have h1 := le_of_mul_le_mul_left h hu
  have h2 : 2 * a * (1 - ρ) ≤ 2 * a + r * (b ^ 2 - a ^ 2 - 2 * a) := by
    have : -(2 * a * (g + 1)) ≤ b ^ 2 - a ^ 2 - 2 * a := by rw [← hg]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hr.le, mul_le_mul_of_nonneg_left hρ
      (by linarith : 0 ≤ 2 * a)]
  have h3 : a + r * b ≤ a * (1 + ρ / 2) := by
    have : r * b ≤ ρ := le_trans (by nlinarith) hρ
    nlinarith
  have hw0 : 0 < w := by rw [hw]; positivity
  have h5 : 0 < 2 * a * (1 - ρ) := by nlinarith
  have h4 : P * (2 * a * (1 - ρ)) ≤ u * (a * (1 + ρ / 2)) ^ 2 := by
    calc _ ≤ (P + w) * (2 * a + r * (b ^ 2 - a ^ 2 - 2 * a)) := by gcongr; linarith
      _ ≤ _ := h1
      _ ≤ _ := by gcongr
  have h6 : a * (2 * (1 - ρ) * P) ≤ a * (u * a * (1 + ρ / 2) ^ 2) := by
    calc _ = P * (2 * a * (1 - ρ)) := by ring
      _ ≤ _ := h4
      _ = _ := by ring
  exact le_of_mul_le_mul_left h6 (by linarith)

lemma exp_neg_five_point_eight_le : exp (-5.8 : ℝ) ≤ 1 / 300 := by
  have : (300 : ℝ) ≤ exp 5.8 := by
    rw [show (5.8 : ℝ) = (5 : ℕ) * 1 + 0.8 by norm_num, exp_add, Real.exp_natCast_mul]
    have c1 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 5
    have c2 := Real.quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 0.8 by norm_num)
    calc (300 : ℝ) ≤ 2.7182818283 ^ 5 * (1 + 0.8 + 0.8 ^ 2 / 2) := by norm_num
      _ ≤ _ := mul_le_mul c1 c2 (by norm_num) (by positivity)
  rw [exp_neg, one_div]
  exact inv_anti₀ (by norm_num) this

lemma exp_neg_eleven_le : exp (-11 : ℝ) ≤ 1 / 59000 := by
  have : (59000 : ℝ) ≤ exp 11 := by
    rw [show (11 : ℝ) = (11 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
    calc (59000 : ℝ) ≤ 2.7182818283 ^ 11 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _
  rw [exp_neg, one_div]
  exact inv_anti₀ (by norm_num) this

/-- The constraints of a middle level force the cap above `11.65`. -/
lemma lt_cap_of_third_level_constraints {k M a b z L : ℝ} (hk : 1 ≤ k) (hM : 0 < M) (ha : 2 < a)
    (hz : 0 < z) (hL : a + b + z = L) (hmean : k * (z + a) + exp (-z) * a = M * b)
    (hP : k + M ≤ exp (-z) * a)
    (hrep : (k + M + exp (-L)) * (exp (-L) * (b ^ 2 - a ^ 2 - 2 * a) + 2 * exp (-z) * a) ≤
      (exp (-L) * b + exp (-z) * a) ^ 2) : 11.65 < L := by
  have hu := exp_pos (-z)
  have hu1 : exp (-z) ≤ 1 := by simpa using hz.le
  have hwr : exp (-L) = exp (-z) * exp (-(a + b)) := by rw [← exp_add, ← hL]; ring_nf
  have hb0 : 0 < b := by
    have : 0 < M * b := by rw [← hmean]; positivity
    exact pos_of_mul_pos_right this hM.le
  have hstep : ∀ κ, 0 < κ → κ * (k + M) ≤ exp (-z) * a → 5.828 * κ ≤ a + b := fun κ hκ hP =>
    gap_lower_bound hκ hk hM (by linarith) hz.le hu1 hL hmean hP
  have hbound : ∀ ρ, exp (-(a + b)) * (a + b + 1) ≤ ρ → ρ < 1 →
      2 * (1 - ρ) * (k + M) ≤ exp (-z) * a * (1 + ρ / 2) ^ 2 := fun ρ h1 h2 =>
    weight_bound ha.le hb0.le rfl hu (exp_pos _) hwr (by positivity) h1 h2 hrep
  have g1 : 5.8 ≤ a + b := by linarith [hstep 1 one_pos (by linarith)]
  have g2 : 11 ≤ a + b := by
    have := hbound 0.0227 ((exp_neg_mul_add_one_le (by norm_num) g1).trans (by
      have := exp_neg_five_point_eight_le
      norm_num at this ⊢; linarith)) (by norm_num)
    linarith [hstep 1.9 (by norm_num) (by norm_num at this ⊢; nlinarith)]
  have := hbound 0.00021 ((exp_neg_mul_add_one_le (by norm_num) g2).trans (by
    linarith [exp_neg_eleven_le])) (by norm_num)
  linarith [hstep 1.999 (by norm_num) (by norm_num at this ⊢; nlinarith)]

/-- A level strictly between the two ends of an optimal spectrum needs a cap above `11.65`. -/
lemma IsOptimalSpectrum.cap_lt [Nonempty ι] {L : ℝ} {x : ι → ℝ}
    (h : IsOptimalSpectrum L x) (hL : 0 < L) (hx : ∀ i, x i ∈ Set.Icc 0 L) {i₀ i₁ j : ι}
    (h0 : x i₀ = 0) (hj : x j = L) (h1 : x i₁ ∈ Set.Ioo 0 L)
    (hlev : ∀ i ≠ i₁, x i = 0 ∨ x i = L) : 11.65 < L := by
  obtain ⟨k, M, a, b, hk, hM, ha, hab, hmean, hP, hrep⟩ :=
    h.third_level_constraints hL hx h0 hj h1 hlev
  exact lt_cap_of_third_level_constraints hk hM ha h1.1 hab hmean hP hrep

/-- **Two energies suffice.** If the cap binds and is at most `11.65`, every optimal spectrum has
only two energies, for any number of levels. -/
lemma IsOptimalSpectrum.two_levels_of_cap_le [Nontrivial ι] {L : ℝ} {x : ι → ℝ}
    (h : IsOptimalSpectrum L x) (hL : 0 < L) (hb : CapBinds (Fintype.card ι) L)
    (hL' : L ≤ 11.65) : ∃ a, ∀ i, x i = a ∨ x i = a + L := by
  obtain ⟨a, i₀, i₁, j, h0, hj, h1, hi⟩ := h.levels hL hb
  refine ⟨a, fun i => ?_⟩
  by_cases hii : i = i₁
  · by_contra hc
    push Not at hc
    subst hii
    have hbox : ∀ i', x i' + -a ∈ Set.Icc 0 L := fun i' => by
      by_cases hii : i' = i
      · subst hii; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
      · rcases hi i' hii with h | h <;> rw [h] <;> constructor <;> linarith
    have := (h.add_const (-a)).cap_lt hL hbox (i₀ := i₀) (j := j) (i₁ := i) (by linarith)
      (by linarith) ⟨by linarith [lt_of_le_of_ne h1.1 (Ne.symm hc.1)],
        by linarith [lt_of_le_of_ne h1.2 hc.2]⟩
      fun i' hii => (hi i' hii).imp (fun h => by linarith) fun h => by linarith
    linarith
  · exact hi i hii

end CanonicalEnsemble.BoundedSpectrum
