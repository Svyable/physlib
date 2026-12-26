/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.Thermodynamics.HeatNetwork.Convergence

/-!
# Connected finite heat networks have a positive Rayleigh gap

## i. Overview

A chain of conducting edges bounds the difference of its endpoint temperatures in terms of
the network dissipation. Finiteness combines these path bounds into a uniform Rayleigh gap.
Conversely, a disconnected component admits a nonconstant temperature vector with zero
dissipation, which remains nonzero after subtracting its capacity-weighted mean.

## ii. Key results

- `HeatNetwork.path_bound`: the temperature difference along a conducting path is controlled
  by the total dissipation.
- `HeatNetwork.exists_pos_hasGap_iff_connected`: the existence of a positive Rayleigh gap
  is equivalent to connectivity.
- `HeatNetwork.hasGap_of_subsingleton`: the mean-zero space of a one-body network is trivial.

## iii. Table of contents

- A. Path bounds
- B. Connectivity and positive gaps
- C. Degenerate network

## iv. References

The heat-balance dissipation and the Rayleigh certificate are defined in
`Physlib.Thermodynamics.HeatNetwork` and its `Convergence` module.
-/

@[expose] public section

open scoped BigOperators

namespace Thermodynamics.HeatNetwork

variable {ι : Type*} [Fintype ι] (N : HeatNetwork ι)

noncomputable section

/-! ## A. Path bounds -/

/-- All bodies are connected by chains of positive-conductance edges. -/
def Connected : Prop :=
  ∀ i j : ι, Relation.ReflTransGen (fun i j ↦ 0 < N.conductance i j) i j

/-- One ordered conducting edge is bounded by the doubled dissipation. -/
lemma edge_sq_le (T : ι → ℝ) {i j : ι} (h : 0 < N.conductance i j) :
    (T i - T j) ^ 2 ≤ (2 / N.conductance i j) * N.dissipation T := by
  have hn (i j : ι) : 0 ≤ N.conductance i j * (T i - T j) ^ 2 :=
    mul_nonneg (N.conductance_nonneg i j) (sq_nonneg _)
  have h₁ : N.conductance i j * (T i - T j) ^ 2 ≤
      ∑ l, N.conductance i l * (T i - T l) ^ 2 :=
    Finset.single_le_sum (fun l _ ↦ hn i l) (Finset.mem_univ j)
  have h₂ : (∑ l, N.conductance i l * (T i - T l) ^ 2) ≤
      ∑ k, ∑ l, N.conductance k l * (T k - T l) ^ 2 :=
    Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ hn k l)
      (Finset.mem_univ i)
  have hb : N.conductance i j * (T i - T j) ^ 2 ≤ 2 * N.dissipation T := by
    unfold dissipation
    linarith [h₁.trans h₂]
  calc
    _ ≤ (2 * N.dissipation T) / N.conductance i j :=
      (le_div_iff₀ h).2 (by simpa [mul_comm] using hb)
    _ = _ := by ring

/-- Every conducting path supplies a finite nonnegative dissipation tariff. -/
lemma path_bound {i j : ι}
    (h : Relation.ReflTransGen (fun i j ↦ 0 < N.conductance i j) i j) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ T : ι → ℝ, (T i - T j) ^ 2 ≤ A * N.dissipation T := by
  induction h with
  | refl => exact ⟨0, le_rfl, fun T ↦ by simp⟩
  | @tail k l hpath hkl ih =>
    obtain ⟨A, hA, hbound⟩ := ih
    let B := 2 / N.conductance k l
    have hB : 0 ≤ B := div_nonneg (by norm_num) hkl.le
    refine ⟨2 * (A + B), mul_nonneg (by norm_num) (add_nonneg hA hB), ?_⟩
    intro T
    calc
      _ ≤ 2 * ((T i - T k) ^ 2 + (T k - T l) ^ 2) := by
        nlinarith [sq_nonneg ((T i - T k) - (T k - T l))]
      _ ≤ _ := by
        have hb : (T k - T l) ^ 2 ≤ B * N.dissipation T := N.edge_sq_le T hkl
        nlinarith [hbound T, hb]

/-! ## B. Connectivity and positive gaps -/

/-- On a nonempty connected network, all pairwise differences share one positive tariff. -/
lemma exists_uniform_tariff (hconn : N.Connected) :
    ∃ B : ℝ, 0 < B ∧ ∀ (T : ι → ℝ) (i j : ι),
      (T i - T j) ^ 2 ≤ B * N.dissipation T := by
  classical
  choose A hA hbound using fun i j ↦ N.path_bound (hconn i j)
  let B := 1 + ∑ i, ∑ j, A i j
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hA i j)
  refine ⟨B, hB, ?_⟩
  intro T i j
  have h₁ : A i j ≤ ∑ l, A i l :=
    Finset.single_le_sum (fun l _ ↦ hA i l) (Finset.mem_univ j)
  have h₂ : (∑ l, A i l) ≤ ∑ k, ∑ l, A k l :=
    Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ hA k l)
      (Finset.mem_univ i)
  have hAB : A i j ≤ B := by dsimp [B]; linarith [h₁.trans h₂]
  exact (hbound i j T).trans (mul_le_mul_of_nonneg_right hAB (N.dissipation_nonneg T))

/-- A shared pairwise tariff yields a positive Rayleigh certificate for mean-zero vectors. -/
lemma hasGap_of_uniform_tariff [Nonempty ι] {B : ℝ} (hB : 0 < B)
    (hbound : ∀ (T : ι → ℝ) (i j : ι), (T i - T j) ^ 2 ≤ B * N.dissipation T) :
    N.HasGap (1 / (B * ∑ i, N.capacity i)) := by
  intro T hT
  have hnonpos : ∃ j, T j ≤ 0 := by
    by_contra! h
    have hp : 0 < N.heat T :=
      Finset.sum_pos (fun j _ ↦ mul_pos (N.capacity_pos j) (h j)) Finset.univ_nonempty
    linarith
  have hnonneg : ∃ j, 0 ≤ T j := by
    by_contra! h
    have hp : N.heat T < 0 :=
      Finset.sum_neg (fun j _ ↦ mul_neg_of_pos_of_neg (N.capacity_pos j) (h j))
        Finset.univ_nonempty
    linarith
  have hs (i : ι) : T i ^ 2 ≤ B * N.dissipation T := by
    by_cases hi : 0 ≤ T i
    · obtain ⟨j, hj⟩ := hnonpos
      exact (show T i ^ 2 ≤ (T i - T j) ^ 2 by
        nlinarith [mul_nonneg hi (neg_nonneg.mpr hj)]).trans (hbound T i j)
    · obtain ⟨j, hj⟩ := hnonneg
      exact (show T i ^ 2 ≤ (T i - T j) ^ 2 by
        nlinarith [mul_nonneg (neg_nonneg.mpr (le_of_not_ge hi)) hj]).trans (hbound T i j)
  have hsum : (∑ i, N.capacity i * T i ^ 2) ≤ (∑ i, N.capacity i) * (B * N.dissipation T) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hs i) (N.capacity_pos i).le
  have hE : 2 * N.deviation 0 T = ∑ i, N.capacity i * T i ^ 2 := by
    unfold deviation
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  calc
    _ = (2 * N.deviation 0 T) / (B * ∑ i, N.capacity i) := by ring
    _ ≤ N.dissipation T := (div_le_iff₀ (mul_pos hB N.sum_capacity_pos)).2 (by
      rw [hE]
      simpa only [mul_comm, mul_left_comm, mul_assoc] using hsum)

/-- A nonempty connected network has a strictly positive Rayleigh gap. -/
lemma exists_pos_hasGap [Nonempty ι] (hconn : N.Connected) :
    ∃ g : ℝ, 0 < g ∧ N.HasGap g := by
  obtain ⟨B, hB, hbound⟩ := N.exists_uniform_tariff hconn
  exact ⟨_, one_div_pos.mpr (mul_pos hB N.sum_capacity_pos),
    N.hasGap_of_uniform_tariff hB hbound⟩

/-- Zero quadratic deviation at reference zero forces every temperature to vanish. -/
lemma eq_zero_of_deviation_zero {T : ι → ℝ} (h : N.deviation 0 T = 0) (i : ι) :
    T i = 0 := by
  simp only [deviation, sub_zero] at h
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ mul_nonneg (div_nonneg (N.capacity_pos i).le (by norm_num)) (sq_nonneg _))).mp
    h i (Finset.mem_univ i)
  have hsq := (mul_eq_zero.mp hz).resolve_left (div_pos (N.capacity_pos i) (by norm_num)).ne'
  rw [pow_two] at hsq
  exact (mul_eq_zero.mp hsq).elim id id

/-- A positive gap forces connectivity, by ruling out component indicator temperatures. -/
lemma connected_of_pos_hasGap [Nonempty ι] {g : ℝ} (hg : 0 < g) (hgap : N.HasGap g) :
    N.Connected := by
  classical
  intro a b
  by_contra hab
  let U (i : ι) : ℝ := if Relation.ReflTransGen (fun i j ↦ 0 < N.conductance i j) a i
    then 1 else 0
  have hU : N.dissipation U = 0 := (N.dissipation_eq_zero_iff U).2 (by
    intro i j hij
    have he : Relation.ReflTransGen (fun i j ↦ 0 < N.conductance i j) a i ↔
        Relation.ReflTransGen (fun i j ↦ 0 < N.conductance i j) a j :=
      ⟨fun hp ↦ hp.tail hij, fun hp ↦ hp.tail (by simpa [N.conductance_symm j i] using hij)⟩
    simp [U, he])
  let T (i : ι) := U i - N.mean U
  have hT : N.heat T = 0 := N.heat_sub_mean_eq_zero U
  have hD : N.dissipation T = 0 := (N.dissipation_sub_ref (N.mean U) U).trans hU
  have hE : 0 ≤ N.deviation 0 T := by
    unfold deviation
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg
      (div_nonneg (N.capacity_pos i).le (by norm_num)) (sq_nonneg _)
  have hz := hgap T hT
  rw [hD] at hz
  have he : N.deviation 0 T = 0 := by
    by_contra hne
    have hp := lt_of_le_of_ne hE (Ne.symm hne)
    exact (not_lt_of_ge hz) (mul_pos (mul_pos (by norm_num) hg) hp)
  have ha := N.eq_zero_of_deviation_zero he a
  have hb := N.eq_zero_of_deviation_zero he b
  have hr : Relation.ReflTransGen (fun i j ↦ 0 < N.conductance i j) a a := .refl
  simp only [T, U, hr, hab, ite_true, ite_false] at ha hb
  linarith

/-- A positive Rayleigh gap exists precisely for a nonempty connected network. -/
lemma exists_pos_hasGap_iff_connected [Nonempty ι] :
    (∃ g : ℝ, 0 < g ∧ N.HasGap g) ↔ N.Connected :=
  ⟨fun ⟨_, hg, hgap⟩ ↦ N.connected_of_pos_hasGap hg hgap, N.exists_pos_hasGap⟩

/-! ## C. Degenerate network -/

/-- A one-body network has only the zero mean-zero vector, so every real gap is valid. -/
lemma hasGap_of_subsingleton [Subsingleton ι] [Nonempty ι] (g : ℝ) : N.HasGap g := by
  intro T hT
  have hz (i : ι) : T i = 0 := by
    have he : N.heat T = (∑ j, N.capacity j) * T i := by
      unfold heat
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [Subsingleton.elim j i]
    rw [he] at hT
    exact (mul_eq_zero.mp hT).resolve_left N.sum_capacity_pos.ne'
  simp [deviation, hz, N.dissipation_nonneg T]

end

end Thermodynamics.HeatNetwork
