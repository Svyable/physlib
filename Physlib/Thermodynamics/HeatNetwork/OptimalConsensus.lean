/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.Thermodynamics.HeatNetwork.FiniteConsensus

/-!
# Optimal finite-time spectral consensus schedules

## i. Overview

Each distinct initially active nonzero eigenvalue must be hit by its reciprocal
step to reach exact consensus. Finite enumeration produces an attaining schedule,
so the minimum number of steps is precisely the number of distinct active
eigenvalues, not the dimension of the nonconstant space.

Under a uniform nonnegative diagonal margin, such a schedule exists precisely
when each active eigenvalue's reciprocal is permitted by every node's exit rate.
The theorem concerns the actual discrete heat update; it is not an approximation
result for the continuous equation.

## ii. Key results

- `physicalEigenvalue_nonneg`: positivity of the physical spectrum.
- `exact_consensus_at_iff`: finite-horizon reciprocal criterion.
- `activeSpectrum_card_le_of_exact`: minimum-step lower bound.
- `exists_optimal_admissible_schedule`: attaining schedule and sharp margin criterion.

## iii. Table of contents

- A. Active spectrum
- B. Exact finite-horizon criterion and lower bound
- C. Optimal admissible schedule
- D. A sharp two-step example

## iv. References

Native physical eigenbasis and finite-time consensus in
`Physlib.Thermodynamics.HeatNetwork.SpectralEuler` and
`Physlib.Thermodynamics.HeatNetwork.FiniteConsensus`.
-/

@[expose] public section

open Finset Filter Topology
open scoped Matrix BigOperators

namespace Thermodynamics.HeatNetwork

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (N : HeatNetwork ι)

/-! ## A. Active spectrum -/

/-- The native physical modes have unit capacity-weighted length. -/
lemma physicalMode_pair_self (k : ι) :
    N.weightedPair (N.physicalMode k) (N.physicalMode k) = 1 := by
  rw [N.physicalMode_pair_repr]
  let b := N.spectralMatrix_hermitian.eigenvectorBasis
  have he : (WithLp.toLp 2 (fun i => N.capacityRoot i * N.physicalMode k i) :
      EuclideanSpace ℝ ι) = b k := by
    ext i
    change N.capacityRoot i * (b k i / N.capacityRoot i) = b k i
    field_simp [(N.capacityRoot_pos i).ne']
  rw [he, b.repr_self]
  simp

/-- Each physical eigenvalue is exactly the dissipation of its normalized mode. -/
lemma physicalEigenvalue_eq_dissipation (k : ι) :
    N.physicalEigenvalue k = N.dissipation (N.physicalMode k) := by
  have he := N.generator_pair_self (N.physicalMode k)
  have hf : N.weightedPair (N.physicalMode k) (N.generator (N.physicalMode k)) =
      N.physicalEigenvalue k * N.weightedPair (N.physicalMode k) (N.physicalMode k) := by
    unfold weightedPair
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [N.physicalMode_eigen]
    ring
  rwa [hf, N.physicalMode_pair_self, mul_one] at he

lemma physicalEigenvalue_nonneg (k : ι) : 0 ≤ N.physicalEigenvalue k := by
  rw [N.physicalEigenvalue_eq_dissipation]
  exact N.dissipation_nonneg _

/-- Distinct nonzero eigenvalues with a nonzero initial physical coordinate. -/
def activeSpectrum (T : ι → ℝ) : Finset ℝ := by
  classical
  exact (univ.filter fun k => N.physicalEigenvalue k ≠ 0 ∧
    N.weightedPair (N.physicalMode k) T ≠ 0).image N.physicalEigenvalue

lemma mem_activeSpectrum (T : ι → ℝ) (lam : ℝ) :
    lam ∈ N.activeSpectrum T ↔ ∃ k, N.physicalEigenvalue k = lam ∧
      N.physicalEigenvalue k ≠ 0 ∧ N.weightedPair (N.physicalMode k) T ≠ 0 := by
  classical
  simp only [activeSpectrum, mem_image, mem_filter, mem_univ, true_and]
  tauto

lemma activeSpectrum_pos (T : ι → ℝ) {lam : ℝ} (hl : lam ∈ N.activeSpectrum T) :
    0 < lam := by
  obtain ⟨k, rfl, hk, _⟩ := (N.mem_activeSpectrum T lam).mp hl
  exact lt_of_le_of_ne (N.physicalEigenvalue_nonneg k) (Ne.symm hk)

/-! ## B. Exact finite-horizon criterion and lower bound -/

omit [DecidableEq ι] in
/-- Exact consensus requires a reciprocal hit for any initially active nonzero
physical eigenmode, independently of the chosen eigenbasis. -/
lemma reciprocal_required_of_exact (v : ι → ℝ) (lam : ℝ) (hl : lam ≠ 0)
    (hv : ∀ i, N.generator v i = lam * v i) (h : ℕ → ℝ)
    (T : ℕ → ι → ℝ)
    (ht : ∀ n i, T (n + 1) i = T n i + h n * (N.inflow (T n) i / N.capacity i))
    (m : ℕ) (hcons : ∀ i, T m i = N.mean (T 0))
    (ha : N.weightedPair v (T 0) ≠ 0) :
    ∃ n < m, lam * h n = 1 := by
  have hT : T m = fun _ => N.mean (T 0) := funext hcons
  have hz : N.weightedPair v (T m) = 0 := by
    rw [hT, N.weightedPair_constant, N.eigenmode_heat_zero v lam hl hv, mul_zero]
  rw [N.mode_product v lam hv h T ht m] at hz
  obtain ⟨n, hn, hp⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_right ha)
  exact ⟨n, mem_range.mp hn, by linarith only [hp]⟩

variable [Nonempty ι]

/-- Exact consensus at step m is equivalent to hitting every initially active
distinct nonzero eigenvalue by a reciprocal step before m. -/
lemma exact_consensus_at_iff (hconn : N.Connected)
    (h : ℕ → ℝ) (T : ℕ → ι → ℝ)
    (ht : ∀ n i, T (n + 1) i = T n i + h n * (N.inflow (T n) i / N.capacity i))
    (m : ℕ) :
    (∀ i, T m i = N.mean (T 0)) ↔
      ∀ lam ∈ N.activeSpectrum (T 0), ∃ n < m, lam * h n = 1 := by
  let r := N.mean (T 0)
  let R : ι → ℝ := fun _ => r
  constructor
  · intro hcons lam hlam
    obtain ⟨k, hk, hk0, ha⟩ := (N.mem_activeSpectrum (T 0) lam).mp hlam
    rw [← hk]
    exact N.reciprocal_required_of_exact _ _ hk0 (N.physicalMode_eigen k)
      h T ht m hcons ha
  · intro hkill i
    have hR : N.heat R = N.heat (T 0) := by
      have hz := N.heat_sub_mean_eq_zero (T 0)
      rw [N.heat_sub_ref] at hz
      change (∑ j, N.capacity j * r) = N.heat (T 0)
      rw [← sum_mul]
      change N.heat (T 0) - (∑ j, N.capacity j) * r = 0 at hz
      linarith only [hz]
    have he (k : ι) : N.weightedPair (N.physicalMode k) (T m) =
        N.weightedPair (N.physicalMode k) R := by
      by_cases hk : N.physicalEigenvalue k = 0
      · let i₀ : ι := Classical.choice ‹Nonempty ι›
        have hc (j : ι) : N.physicalMode k j = N.physicalMode k i₀ :=
          N.null_mode_constant (N.physicalMode k) hconn
            (fun j => by rw [N.physicalMode_eigen, hk, zero_mul]) j i₀
        rw [N.constant_mode_pair _ _ hc, N.constant_mode_pair _ _ hc,
          N.variable_euler_heat h T ht m, hR]
      · have hz : N.weightedPair (N.physicalMode k) R = 0 := by
          change N.weightedPair (N.physicalMode k) (fun _ => r) = 0
          rw [N.weightedPair_constant, N.eigenmode_heat_zero _ _ hk
            (N.physicalMode_eigen k), mul_zero]
        rw [hz, N.mode_product _ _ (N.physicalMode_eigen k) h T ht m]
        by_cases ha : N.weightedPair (N.physicalMode k) (T 0) = 0
        · rw [ha, mul_zero]
        · have hm : N.physicalEigenvalue k ∈ N.activeSpectrum (T 0) :=
            (N.mem_activeSpectrum _ _).mpr ⟨k, rfl, hk, ha⟩
          obtain ⟨n, hn, hp⟩ := hkill _ hm
          have hp' : (∏ j ∈ range m, (1 - N.physicalEigenvalue k * h j)) = 0 :=
            Finset.prod_eq_zero (mem_range.mpr hn) (by rw [hp, sub_self])
          rw [hp', zero_mul]
    change T m i = R i
    calc
      _ = ∑ k, N.weightedPair (N.physicalMode k) (T m) * N.physicalMode k i :=
        N.physicalMode_expansion (T m) i
      _ = ∑ k, N.weightedPair (N.physicalMode k) R * N.physicalMode k i := by
        apply sum_congr rfl
        intro k _
        rw [he k]
      _ = _ := (N.physicalMode_expansion R i).symm

/-- No trajectory can attain consensus in fewer steps than its distinct active
spectrum size, even if no positivity or diagonal cap is imposed. -/
lemma activeSpectrum_card_le_of_exact (hconn : N.Connected) (h : ℕ → ℝ)
    (T : ℕ → ι → ℝ)
    (ht : ∀ n i, T (n + 1) i = T n i + h n * (N.inflow (T n) i / N.capacity i))
    (m : ℕ) (hcons : ∀ i, T m i = N.mean (T 0)) :
    (N.activeSpectrum (T 0)).card ≤ m := by
  classical
  have hh := (N.exact_consensus_at_iff hconn h T ht m).mp hcons
  have hsub : N.activeSpectrum (T 0) ⊆ (range m).image (fun n => (h n)⁻¹) := by
    intro lam hlam
    obtain ⟨n, hn, hp⟩ := hh lam hlam
    refine mem_image.mpr ⟨n, mem_range.mpr hn, ?_⟩
    have hn0 : h n ≠ 0 := by intro hz; rw [hz, mul_zero] at hp; norm_num at hp
    apply (mul_left_cancel₀ hn0)
    rw [mul_inv_cancel₀ hn0, mul_comm, hp]
  calc
    _ ≤ ((range m).image (fun n => (h n)⁻¹)).card := card_le_card hsub
    _ ≤ (range m).card := card_image_le
    _ = m := card_range m

/-! ## C. Optimal admissible schedule -/

omit [Nonempty ι] in
/-- Enumerate the distinct active eigenvalues and use each reciprocal once. -/
def spectralStep (T : ι → ℝ) (n : ℕ) : ℝ :=
  if hn : n < (N.activeSpectrum T).card then
    (↑((N.activeSpectrum T).equivFin.symm ⟨n, hn⟩) : ℝ)⁻¹
  else 0

omit [Nonempty ι] in
lemma spectralStep_nonneg (T : ι → ℝ) (n : ℕ) : 0 ≤ N.spectralStep T n := by
  unfold spectralStep
  split
  · exact inv_nonneg.mpr (N.activeSpectrum_pos T (Subtype.property _)).le
  · exact le_rfl

omit [Nonempty ι] in
lemma spectralStep_zero (T : ι → ℝ) {n : ℕ} (hn : (N.activeSpectrum T).card ≤ n) :
    N.spectralStep T n = 0 := by
  simp [spectralStep, not_lt.mpr hn]

omit [Nonempty ι] in
lemma spectralStep_summable (T : ι → ℝ) :
    Summable fun n => ‖N.spectralStep T n‖ := by
  refine summable_of_ne_finset_zero (s := range (N.activeSpectrum T).card) (fun n hn => ?_)
  rw [N.spectralStep_zero T (not_lt.mp (fun h => hn (mem_range.mpr h))), norm_zero]

omit [Nonempty ι] in
/-- Every active eigenvalue is hit by the enumerating schedule. -/
lemma spectralStep_hits (T : ι → ℝ) {lam : ℝ} (hl : lam ∈ N.activeSpectrum T) :
    ∃ n < (N.activeSpectrum T).card, lam * N.spectralStep T n = 1 := by
  let x : N.activeSpectrum T := ⟨lam, hl⟩
  let k := (N.activeSpectrum T).equivFin x
  refine ⟨k.val, k.isLt, ?_⟩
  unfold spectralStep
  rw [dite_eq_left k.isLt]
  change lam * (↑((N.activeSpectrum T).equivFin.symm k) : ℝ)⁻¹ = 1
  dsimp [k]
  rw [Equiv.symm_apply_apply]
  exact mul_inv_cancel₀ (N.activeSpectrum_pos T hl).ne'

omit [DecidableEq ι] [Nonempty ι] in
/-- The actual discrete temperature trajectory for a specified schedule. -/
def scheduledEuler (h : ℕ → ℝ) (T : ι → ℝ) : ℕ → ι → ℝ
  | 0 => T
  | n + 1 => fun i => scheduledEuler h T n i +
      h n * (N.inflow (scheduledEuler h T n) i / N.capacity i)

omit [DecidableEq ι] [Nonempty ι] in
lemma scheduledEuler_update (h : ℕ → ℝ) (T : ι → ℝ) (n : ℕ) (i : ι) :
    N.scheduledEuler h T (n + 1) i = N.scheduledEuler h T n i +
      h n * (N.inflow (N.scheduledEuler h T n) i / N.capacity i) := rfl

omit [Nonempty ι] in
/-- The reciprocal of every active eigenvalue must satisfy the uniform margin. -/
def SpectrumAdmissible (T : ι → ℝ) (eta : ℝ) : Prop :=
  ∀ lam ∈ N.activeSpectrum T, ∀ i, N.exitRate i ≤ lam * (1 - eta)

omit [Nonempty ι] in
lemma spectralStep_margin (T : ι → ℝ) (eta : ℝ) (hη : eta ≤ 1)
    (ha : N.SpectrumAdmissible T eta) (n : ℕ) (i : ι) :
    N.spectralStep T n * N.exitRate i ≤ 1 - eta := by
  unfold spectralStep
  split
  · rename_i hn
    let x := (N.activeSpectrum T).equivFin.symm ⟨n, hn⟩
    have hp : 0 < (x : ℝ) := N.activeSpectrum_pos T x.property
    change (x : ℝ)⁻¹ * N.exitRate i ≤ 1 - eta
    rw [mul_comm, ← div_eq_mul_inv]
    exact (div_le_iff₀ hp).mpr (by simpa only [mul_comm] using ha x x.property i)
  · simpa only [zero_mul] using (sub_nonneg.mpr hη)

/-- The distinct-eigenvalue enumeration always attains the optimal horizon,
without requiring a positivity cap. -/
lemma scheduledEuler_exact (hconn : N.Connected) (T : ι → ℝ) :
    ∀ i, N.scheduledEuler (N.spectralStep T) T (N.activeSpectrum T).card i = N.mean T := by
  have he := (N.exact_consensus_at_iff hconn (N.spectralStep T)
    (N.scheduledEuler (N.spectralStep T) T)
    (N.scheduledEuler_update (N.spectralStep T) T) (N.activeSpectrum T).card).mpr
      (fun lam hl => N.spectralStep_hits T hl)
  exact he

/-- Any admissible exact consensus schedule must permit every active reciprocal. -/
lemma spectrumAdmissible_of_exact (hconn : N.Connected) (eta : ℝ)
    (h : ℕ → ℝ) (T : ℕ → ι → ℝ)
    (hm : ∀ n i, h n * N.exitRate i ≤ 1 - eta)
    (ht : ∀ n i, T (n + 1) i = T n i + h n * (N.inflow (T n) i / N.capacity i))
    (m : ℕ) (he : ∀ i, T m i = N.mean (T 0)) :
    N.SpectrumAdmissible (T 0) eta := by
  intro lam hlam i
  obtain ⟨n, _, hn⟩ := (N.exact_consensus_at_iff hconn h T ht m).mp he lam hlam
  have hh := mul_le_mul_of_nonneg_left (hm n i) (N.activeSpectrum_pos _ hlam).le
  rwa [← mul_assoc, hn, one_mul] at hh

/-- The exact admissible-schedule theorem: a finite-support nonnegative schedule
attains the minimum horizon if and only if all initially active reciprocals
are permitted by the margin. -/
lemma exists_optimal_admissible_schedule (hconn : N.Connected) (T : ι → ℝ)
    (eta : ℝ) (hη : eta ≤ 1) :
    N.SpectrumAdmissible T eta ↔
      ∃ h : ℕ → ℝ, (∀ n, 0 ≤ h n) ∧ Summable (fun n => ‖h n‖) ∧
        (∀ n i, h n * N.exitRate i ≤ 1 - eta) ∧
        (∀ i, N.scheduledEuler h T (N.activeSpectrum T).card i = N.mean T) := by
  constructor
  · intro ha
    exact ⟨N.spectralStep T, N.spectralStep_nonneg T, N.spectralStep_summable T,
      N.spectralStep_margin T eta hη ha, N.scheduledEuler_exact hconn T⟩
  · rintro ⟨h, _, _, hm, he⟩
    exact N.spectrumAdmissible_of_exact hconn eta h (N.scheduledEuler h T) hm
      (N.scheduledEuler_update h T) (N.activeSpectrum T).card he

end

/-! ## D. A sharp two-step example -/

namespace OptimalConsensusExamples

noncomputable section

/-- Unit capacities on a triangle with conductance 2 on edges incident
to body 1, and conductance 3 on the remaining edge. -/
def triangle : HeatNetwork (Fin 3) where
  capacity := fun _ => 1
  conductance := fun i j => if i = j then 0 else if i = 1 ∨ j = 1 then 2 else 3
  capacity_pos := fun _ => zero_lt_one
  conductance_nonneg := fun i j => by
    by_cases h : i = j
    · simp [h]
    · by_cases h' : i = 1 ∨ j = 1 <;> simp [h, h']
  conductance_symm := fun i j => by
    by_cases h : i = j
    · subst j
      rfl
    · simp [h, Ne.symm h, or_comm]

lemma triangle_connected : triangle.Connected := by
  intro i j
  by_cases h : i = j
  · subst j
    exact .refl
  · apply Relation.ReflTransGen.single
    simp only [triangle, h, ite_false]
    split <;> norm_num

lemma triangle_exit_le_five (i : Fin 3) : triangle.exitRate i ≤ 5 := by
  fin_cases i <;> norm_num [exitRate, eulerRate, triangle, Fin.sum_univ_succ]

/-- Two different physical modes, with eigenvalues eight and six. -/
def modeEight (i : Fin 3) : ℝ := if i = 0 then 1 else if i = 2 then -1 else 0

/-- Symmetric endpoint mode with eigenvalue six. -/
def modeSix (i : Fin 3) : ℝ := if i = 1 then -2 else 1

lemma mode_eight_eigen (i : Fin 3) :
    triangle.generator modeEight i = 8 * modeEight i := by
  fin_cases i <;> norm_num [generator, inflow, triangle, modeEight, Fin.sum_univ_succ]

lemma mode_six_eigen (i : Fin 3) :
    triangle.generator modeSix i = 6 * modeSix i := by
  fin_cases i <;> norm_num [generator, inflow, triangle, modeSix, Fin.sum_univ_succ]

lemma mode_eight_pair (T : Fin 3 → ℝ) :
    triangle.weightedPair modeEight T = T 0 - T 2 := by
  norm_num [weightedPair, triangle, modeEight, Fin.sum_univ_succ]
  ring

lemma mode_six_pair (T : Fin 3 → ℝ) :
    triangle.weightedPair modeSix T = T 0 - 2 * T 1 + T 2 := by
  norm_num [weightedPair, triangle, modeSix, Fin.sum_univ_succ]
  ring

/-- For an initial profile with both modes present, no single step can attain
consensus, even without the diagonal cap. -/
lemma triangle_no_one_step (T : Fin 3 → ℝ)
    (ha : T 0 ≠ T 2) (hb : T 0 - 2 * T 1 + T 2 ≠ 0) (h : ℕ → ℝ) :
    ¬ ∀ i, triangle.scheduledEuler h T 1 i = triangle.mean T := by
  intro he
  have h8 : triangle.weightedPair modeEight T ≠ 0 := by
    rw [mode_eight_pair]
    exact sub_ne_zero.mpr ha
  have h6 : triangle.weightedPair modeSix T ≠ 0 := by rwa [mode_six_pair]
  obtain ⟨n, hn, h₁⟩ := triangle.reciprocal_required_of_exact modeEight 8
    (by norm_num) mode_eight_eigen h (triangle.scheduledEuler h T)
    (triangle.scheduledEuler_update h T) 1 he h8
  obtain ⟨m, hm, h₂⟩ := triangle.reciprocal_required_of_exact modeSix 6
    (by norm_num) mode_six_eigen h (triangle.scheduledEuler h T)
    (triangle.scheduledEuler_update h T) 1 he h6
  have en : n = 0 := by omega
  have em : m = 0 := by omega
  rw [en] at h₁
  rw [em] at h₂
  linarith only [h₁, h₂]

/-- Reciprocal steps, followed by zero increments. -/
def triangleStep (n : ℕ) : ℝ := if n = 0 then 1 / 6 else if n = 1 then 1 / 8 else 0

lemma triangle_step_margin (n : ℕ) (i : Fin 3) :
    triangleStep n * triangle.exitRate i ≤ 1 - (1 / 6 : ℝ) := by
  have h := triangle_exit_le_five i
  unfold triangleStep
  split
  · linarith
  · split <;> linarith

/-- Two admissible steps attain exact consensus for every initial profile. -/
lemma triangle_two_steps (T : Fin 3 → ℝ) (i : Fin 3) :
    triangle.scheduledEuler triangleStep T 2 i = triangle.mean T := by
  fin_cases i <;>
    norm_num [scheduledEuler, triangleStep, inflow, triangle, mean, heat,
      Fin.sum_univ_succ] <;> ring

end

end OptimalConsensusExamples

end Thermodynamics.HeatNetwork
