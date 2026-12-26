/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.QutritMixture
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.QutritObstruction

/-!
# A rational qutrit box invisible to linear separators

At mesh 1/25 take index zero on loops and 24 on exchanges. No trial
is in this open box. The average of three trial costs is strictly
inside. Even a separator using the exact variational value fails.
-/

@[expose] public section
open Finset
namespace QuantumRelaxation.Grid
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : OrthonormalBasis (Fin 3) ℂ H)
local notation "Q" => (fun _ : Fin 3 => (1:ℝ)/3)
local notation "F" => (face (1/25) 1)

def hiddenCell (k : Fin 3 × Fin 3) : ℕ := if k.1 = k.2 then 0 else 24

def thirds (_ : Fin 3) : ℚ := 1/3

lemma hidden_faces (k : Fin 3 × Fin 3) :
    (((1/25 : ℚ) : ℝ) * hiddenCell k + ((1/25 : ℚ) : ℝ)) = F k := by
  unfold hiddenCell face
  split <;> norm_num

lemma empty_qutrit : ¬ ∃ x : Trial e Q, ∀ k, cost x k < F k := by
  rintro ⟨x,hx⟩
  have h := three_box_bound x hx
  norm_num at h

lemma hidden_infeasible : hiddenCell ∉ feasible e thirds (1/25) := by
  rintro ⟨x,hx⟩
  have he : (fun i => (thirds i : ℝ)) = Q := by funext i; norm_num [thirds]
  apply empty_qutrit e
  rw [← he]
  exact ⟨x,fun k => (hx k).trans_eq (hidden_faces k)⟩

lemma interior_average (k : Fin 3 × Fin 3) :
    (∑ i, cost (spikeTrial e i) k) / 3 < F k := by
  rcases k with ⟨j,l⟩
  rw [spike_average]
  simp only [face]
  split
  · norm_num
  linarith only [charge_strict]

/-- In particular even an unrestricted linear functional cannot strictly
separate the open box from all physical cost vectors. -/
lemma no_linear_boundary (L : ((Fin 3 × Fin 3) → ℝ) →ₗ[ℝ] ℝ) (b : ℝ)
    (h : ∀ x : Trial e Q, b ≤ L (cost x)) :
    ∃ y, (∀ k, y k < F k) ∧ b ≤ L y := by
  refine ⟨(3:ℝ)⁻¹ • ∑ i, cost (spikeTrial e i),fun k => ?_,?_⟩
  · simpa only [Pi.smul_apply,smul_eq_mul,Fin.sum_univ_succ,Pi.add_apply,Pi.zero_apply,div_eq_inv_mul] using interior_average e k
  rw [map_smul,map_sum,smul_eq_mul]
  have hh := sum_le_sum (s := univ) (fun i _ => h (spikeTrial e i))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hh
  linarith

lemma exact_separator_fails (r : Fin 3 → Fin 3 → ℝ) (hr : ∀ i j, 0 ≤ r i j)
    (hp : ∃ i j, 0 < r i j) :
    optimum e Q r < ∑ k : Fin 3 × Fin 3, r k.1 k.2 * F k := by
  obtain ⟨i,j,hij⟩ := hp
  have h := sum_le_sum (s := univ) fun a =>
    fun _ => score_bound (fun _ => by norm_num : ∀ i, 0 < Q i) hr (spikeTrial e a)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,score_sum] at h
  rw [sum_comm] at h
  have hu : (∑ k : Fin 3 × Fin 3, ∑ a, r k.1 k.2 * cost (spikeTrial e a) k) <
      3 * ∑ k : Fin 3 × Fin 3, r k.1 k.2 * F k := by
    rw [mul_sum]
    refine sum_lt_sum (fun k _ => ?_) ⟨(i,j),mem_univ _,?_⟩
    · rw [← mul_sum]
      linarith only [mul_le_mul_of_nonneg_left (interior_average e k).le (hr k.1 k.2)]
    rw [← mul_sum]
    linarith only [mul_lt_mul_of_pos_left (interior_average e (i,j)) hij]
  linarith only [h,hu]

end QuantumRelaxation.Grid
