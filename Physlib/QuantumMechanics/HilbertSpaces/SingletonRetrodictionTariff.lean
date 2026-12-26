/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.QuantumMechanics.HilbertSpaces.WeakCoordinates

/-!

# Binary basis queries and the sharp singleton confidence price

## i. Overview

The weak-coordinate algebra is linked to actual intermediate binary Lüders queries onto
spans of subsets of an orthonormal basis. The normalized confidence is the ratio of
the corresponding squared weak amplitudes; the total retained weight includes the
context-dependent factor and is distinct from undisturbed selection.

For disjoint singleton queries with one spare basis coordinate, the minimum real total
variation is exactly the larger of one and twice the sum of the individual lower quotas
minus one. The arbitrary-weight realization theorem turns this into an attained
undisturbed selection probability. With perfect confidence and m positive singleton queries,
this probability is `1 / (2*m - 1)^2`. For two ninety-percent confidence queries the undisturbed
probability is one quarter, whereas the retained probability of each actual binary query is
five thirty-seconds. These are separate experiments, not a claim about a joint measurement.

## ii. Key results

- `QuantumMechanics.basisQuery_binaryRetrodiction`: actual query and retention law.
- `QuantumMechanics.singletonTariff_le_sum_abs`: lower price certificate.
- `QuantumMechanics.exists_singletonTariff_real_sharp`: attained real price.
- `QuantumMechanics.singletonTariff_success_bound`: quantum success upper bound.
- `QuantumMechanics.exists_singletonTariff_sharp`: exact optimal preparation and postselection.
- `QuantumMechanics.exists_two_ninety_actual`: exact difference between undisturbed and actual
  measured-context probabilities.

## iii. Table of contents

- A. Actual basis-subset queries
- B. Sharp real singleton tariff
- C. Attainable confidence price

## iv. References

* Y. Aharonov and L. Vaidman, Complete description of a quantum system at a given time,
  J. Phys. A: Math. Gen. 24 (1991), 2315--2328.
* The finite projective Aharonov--Bergmann--Lebowitz rule underlies the query interpretation.

-/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace QuantumMechanics

/-!

## A. Actual basis-subset queries

-/

section BasisQuery

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The physical affirmative subspace of the binary query on a subset of a basis. -/
noncomputable def basisQuery (B : OrthonormalBasis ι ℂ H) (S : Finset ι) : Submodule ℂ H :=
  Submodule.span ℂ (B '' (S : Set ι))

/-- The transition amplitude of an actual basis-subset projection is the coordinate sum. -/
lemma basisQuery_inner [FiniteDimensional ℂ H] (B : OrthonormalBasis ι ℂ H)
    (S : Finset ι) (a b : H) :
    ⟪b, (basisQuery B S).starProjection a⟫_ℂ =
      ∑ i ∈ S, ⟪b, B i⟫_ℂ * ⟪B i, a⟫_ℂ := by
  classical
  let U := Submodule.span ℂ (S.image B : Set H)
  have hU : U = basisQuery B S := by
    simp only [U, basisQuery, Finset.coe_image]
  rw [← hU]
  let C : OrthonormalBasis S ℂ U := OrthonormalBasis.span B.orthonormal S
  have hCi (i : S) : (C i : H) = B i := OrthonormalBasis.span_apply B.orthonormal S i
  rw [C.starProjection_eq_sum_rankOne]
  simp only [_root_.sum_apply, InnerProductSpace.rankOne_apply, inner_sum, inner_smul_right, hCi]
  calc
    _ = ∑ i ∈ S, ⟪B i, a⟫_ℂ * ⟪b, B i⟫_ℂ :=
      Finset.sum_coe_sort S (fun i => ⟪B i, a⟫_ℂ * ⟪b, B i⟫_ℂ)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      ring

/-- Actual projective retrodiction on a basis subset: both conditional law and the total
retained probability, kept as distinct quantities. -/
lemma basisQuery_binaryRetrodiction [FiniteDimensional ℂ H]
    (B : OrthonormalBasis ι ℂ H) (S : Finset ι) (a b : H) (ht : ⟪b, a⟫_ℂ ≠ 0) :
    binaryRetrodiction a b (basisQuery B S) = some (weakBinaryWeight (∑ i ∈ S,
      weakCoordinate B a b i)) ∧
    binaryRetention a b (basisQuery B S) = ‖⟪b, a⟫_ℂ‖ ^ 2 *
      (‖∑ i ∈ S, weakCoordinate B a b i‖ ^ 2 + ‖1 - ∑ i ∈ S, weakCoordinate B a b i‖ ^ 2) := by
  let K := basisQuery B S
  let t := ⟪b, a⟫_ℂ
  let z := ∑ i ∈ S, weakCoordinate B a b i
  have hp : ⟪b, K.starProjection a⟫_ℂ = t * z := by
    change ⟪b, (basisQuery B S).starProjection a⟫_ℂ = t * z
    rw [basisQuery_inner]
    simp only [z, weakCoordinate, ← Finset.sum_div]
    field_simp [t, ht]
    rfl
  have hc : ⟪b, Kᗮ.starProjection a⟫_ℂ = t * (1 - z) := by
    rw [Submodule.starProjection_orthogonal]
    simp [inner_sub_right, hp, t]
    ring
  have hr : binaryRetention a b K = ‖t‖ ^ 2 * (‖z‖ ^ 2 + ‖1 - z‖ ^ 2) := by
    simp only [binaryRetention, projectiveJointWeight, hp, hc, norm_mul, mul_pow]
    ring
  have htp : 0 < ‖t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ht)
  have hzp : 0 < ‖z‖ ^ 2 + ‖1 - z‖ ^ 2 := by
    by_cases hz : z = 0
    · simp [hz]
    · have hpos := sq_pos_of_pos (norm_pos_iff.mpr hz)
      linarith only [hpos, sq_nonneg ‖1 - z‖]
  have hret : 0 < binaryRetention a b K := by rw [hr]; exact mul_pos htp hzp
  change binaryRetrodiction a b K = some (weakBinaryWeight z) ∧
    binaryRetention a b K = ‖t‖ ^ 2 * (‖z‖ ^ 2 + ‖1 - z‖ ^ 2)
  refine ⟨?_, hr⟩
  rw [binaryRetrodiction, ite_eq_left hret, projectiveJointWeight, hp, norm_mul, mul_pow, hr,
    weakBinaryWeight]
  congr 1
  field_simp [show ‖t‖ ≠ 0 from norm_ne_zero_iff.mpr ht]

end BasisQuery

/-!

## B. Sharp real singleton tariff

-/

section SingletonTariff

variable {ι : Type*} [Fintype ι]

/-- Required lower quota for a confidence ratio k. -/
noncomputable def singletonQuota (k : ι → ℝ) (i : ι) : ℝ := 1 / (1 + k i)

/-- The exact minimal total variation with one spare coordinate. -/
noncomputable def singletonTariff (k : ι → ℝ) : ℝ :=
  max 1 (2 * (∑ i, singletonQuota k i) - 1)

lemma singletonTariff_pos (k : ι → ℝ) : 0 < singletonTariff k :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

/-- Every real vector meeting the singleton lower quotas pays at least the tariff. -/
lemma singletonTariff_le_sum_abs (k : ι → ℝ) (hk0 : ∀ i, 0 ≤ k i)
    (x : Option ι → ℝ) (hx : ∑ i, x i = 1) (h : ∀ i, 1 ≤ (1 + k i) * x (some i)) :
    singletonTariff k ≤ ∑ i, |x i| := by
  have hq i : singletonQuota k i ≤ x (some i) := by
    rw [singletonQuota, div_le_iff₀ (by linarith [hk0 i] : 0 < 1 + k i)]
    simpa [mul_comm] using h i
  have hnonneg i : 0 ≤ x (some i) := by
    have hp : 0 ≤ singletonQuota k i := div_nonneg zero_le_one (by linarith [hk0 i])
    exact hp.trans (hq i)
  have hsum : (∑ i, singletonQuota k i) ≤ ∑ i, x (some i) :=
    Finset.sum_le_sum (fun i _ => hq i)
  rw [Fintype.sum_option] at hx
  rw [singletonTariff, Fintype.sum_option]
  have habs : (∑ i, |x (some i)|) = ∑ i, x (some i) :=
    Finset.sum_congr rfl (fun i _ => abs_of_nonneg (hnonneg i))
  rw [habs]
  apply max_le
  · linarith only [hx, le_abs_self (x none)]
  · linarith only [hx, hsum, neg_le_abs (x none)]

/-- The lower quotas and the remaining mass on the spare coordinate attain the price;
the upper confidence inequalities hold for every nonnegative k. -/
lemma exists_singletonTariff_real_sharp (k : ι → ℝ) (hk0 : ∀ i, 0 ≤ k i) :
    ∃ x : Option ι → ℝ, (∑ i, x i = 1) ∧
      (∑ i, |x i| = singletonTariff k) ∧
      (∀ i, x (some i) = singletonQuota k i) ∧
      ∀ i, 1 ≤ (1 + k i) * x (some i) ∧ (1 - k i) * x (some i) ≤ 1 := by
  let A := ∑ i, singletonQuota k i
  let x : Option ι → ℝ := fun | none => 1 - A | some i => singletonQuota k i
  have hpos i : 0 < 1 + k i := by linarith [hk0 i]
  have hq0 i : 0 ≤ singletonQuota k i := div_nonneg zero_le_one (hpos i).le
  have hqEq i : (1 + k i) * singletonQuota k i = 1 := by
    unfold singletonQuota
    field_simp [(hpos i).ne']
  refine ⟨x, ?_, ?_, fun _ => rfl, ?_⟩
  · rw [Fintype.sum_option]
    change 1 - A + A = 1
    ring
  · rw [Fintype.sum_option]
    have habs : (∑ i, |x (some i)|) = A :=
      Finset.sum_congr rfl (fun i _ => abs_of_nonneg (hq0 i))
    rw [habs]
    change |1 - A| + A = max 1 (2 * A - 1)
    by_cases hA : A ≤ 1
    · rw [abs_of_nonneg (by linarith : 0 ≤ 1 - A), max_eq_left (by linarith)]
      ring
    · rw [abs_of_nonpos (by linarith : 1 - A ≤ 0), max_eq_right (by linarith)]
      ring
  · intro i
    change 1 ≤ (1 + k i) * singletonQuota k i ∧ (1 - k i) * singletonQuota k i ≤ 1
    refine ⟨(hqEq i).ge, ?_⟩
    calc
      _ ≤ (1 + k i) * singletonQuota k i :=
        mul_le_mul_of_nonneg_right (by linarith [hk0 i]) (hq0 i)
      _ = 1 := hqEq i

lemma singletonTariff_perfect (hι : 0 < Fintype.card ι) :
    singletonTariff (fun _ : ι => 0) = 2 * (Fintype.card ι : ℝ) - 1 := by
  have hn : 1 ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hι
  simp only [singletonTariff, singletonQuota, add_zero, div_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  exact max_eq_right (by linarith)

end SingletonTariff

/-!

## C. Attainable confidence price

-/

section Attainment

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- If every separately queried singleton attains its target confidence, the undisturbed
selection probability cannot exceed the reciprocal squared tariff. -/
lemma singletonTariff_success_bound (B : OrthonormalBasis (Option ι) ℂ H)
    (a b : H) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ht : ⟪b, a⟫_ℂ ≠ 0)
    (k : ι → ℝ) (hk0 : ∀ i, 0 ≤ k i) (hk1 : ∀ i, k i ≤ 1)
    (h : ∀ i, 1 / (1 + (k i) ^ 2) ≤ weakBinaryWeight (weakCoordinate B a b (some i))) :
    ‖⟪b, a⟫_ℂ‖ ^ 2 ≤ 1 / (singletonTariff k) ^ 2 := by
  let w := weakCoordinate B a b
  let x : Option ι → ℝ := fun i => (w i).re
  have hw : ∑ i, w i = 1 := weakCoordinate_sum B a b ht
  have hx : ∑ i, x i = 1 := by simpa [x, Complex.re_sum] using congrArg Complex.re hw
  have hq i : 1 ≤ (1 + k i) * x (some i) := by
    have hratio := (weakBinaryWeight_confidence_iff (k i) (hk0 i) _).mp (h i)
    exact ((real_confidence_iff (k i) (x (some i)) (hk0 i) (hk1 i)).mp
      (confidence_constraint_re (k i) (hk0 i) (hk1 i) _ hratio)).1
  have hL : singletonTariff k ≤ ∑ i, ‖w i‖ :=
    (singletonTariff_le_sum_abs k hk0 x hx hq).trans
      (Finset.sum_le_sum (fun i _ => Complex.abs_re_le_norm _))
  apply (le_div_iff₀ (sq_pos_of_pos (singletonTariff_pos k))).2
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (singletonTariff_pos k).le hL 2) (sq_nonneg _)).trans
      (weakCoordinate_cost_le B a b ha hb ht)

/-- Each quota is realized by a pair of unit vectors with optimal undisturbed selection
probability. The singleton weak coordinates are exactly the real quota values. -/
lemma exists_singletonTariff_sharp (B : OrthonormalBasis (Option ι) ℂ H)
    (k : ι → ℝ) (hk0 : ∀ i, 0 ≤ k i) (hk1 : ∀ i, k i ≤ 1) :
    ∃ a b : H, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ⟪b, a⟫_ℂ ≠ 0 ∧
      (∀ i, weakCoordinate B a b (some i) = (singletonQuota k i : ℂ)) ∧
      (∀ i, 1 / (1 + (k i) ^ 2) ≤ weakBinaryWeight (weakCoordinate B a b (some i))) ∧
      ‖⟪b, a⟫_ℂ‖ ^ 2 = 1 / (singletonTariff k) ^ 2 := by
  obtain ⟨x, hsum, hcost, hquota, hconf⟩ := exists_singletonTariff_real_sharp k hk0
  let w : Option ι → ℂ := fun i => (x i : ℂ)
  have hw : ∑ i, w i = 1 := by
    change ∑ i, (x i : ℂ) = 1
    rw [← Complex.ofReal_sum, hsum, Complex.ofReal_one]
  obtain ⟨a, b, ha, hb, ht, hweak, hopt⟩ := exists_weakCoordinate_sharp B w hw
  have hL : ∑ i, ‖w i‖ = singletonTariff k := by
    simpa [w, Complex.norm_real, Real.norm_eq_abs] using hcost
  refine ⟨a, b, ha, hb, ht, ?_, ?_, ?_⟩
  · intro i
    rw [hweak, show w (some i) = (singletonQuota k i : ℂ) by simp [w, hquota]]
  · intro i
    apply (weakBinaryWeight_confidence_iff (k i) (hk0 i) _).mpr
    rw [hweak]
    change ‖1 - (x (some i) : ℂ)‖ ≤ k i * ‖(x (some i) : ℂ)‖
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (real_confidence_iff _ _ (hk0 i) (hk1 i)).mpr (hconf i)
  · rwa [hL] at hopt

/-- For two disjoint ninety-percent confidence queries the exact optimum undisturbed
selection probability is one quarter. -/
lemma singletonTariff_two_ninety :
    1 / (singletonTariff (fun _ : Fin 2 => (1 / 3 : ℝ))) ^ 2 = (1 / 4 : ℝ) := by
  norm_num [singletonTariff, singletonQuota, Fin.sum_univ_two, max_def]

/-- Attained ninety-percent confidence on two separate actual projective queries:
the undisturbed selection probability is one quarter but each measured context
retains only five thirty-seconds. -/
lemma exists_two_ninety_actual [FiniteDimensional ℂ H]
    (B : OrthonormalBasis (Option (Fin 2)) ℂ H) :
    ∃ a b : H, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ⟪b, a⟫_ℂ ≠ 0 ∧
      ‖⟪b, a⟫_ℂ‖ ^ 2 = 1 / 4 ∧ ∀ i : Fin 2,
      binaryRetrodiction a b (basisQuery B {some i}) = some (9 / 10) ∧
      binaryRetention a b (basisQuery B {some i}) = 5 / 32 := by
  obtain ⟨a, b, ha, hb, ht, hquota, _, hopt⟩ :=
    exists_singletonTariff_sharp B (fun _ => (1 / 3 : ℝ)) (by norm_num) (by norm_num)
  have hsuccess := hopt.trans singletonTariff_two_ninety
  refine ⟨a, b, ha, hb, ht, hsuccess, ?_⟩
  intro i
  have h := basisQuery_binaryRetrodiction B {some i} a b ht
  rw [Finset.sum_singleton, hquota i, hsuccess] at h
  norm_num [singletonQuota, weakBinaryWeight, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

end Attainment

end QuantumMechanics
