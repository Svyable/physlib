/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.CostGeometry
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.ResetCompactness

/-!
# Three diagonal witnesses for failure of linear separation

Permute the spectrum (1/2, 1/4, 1/4). Every diagonal jump costs zero
and each exchange is charged twice across the three states.
-/

@[expose] public section
noncomputable section
open Finset Real
namespace QuantumRelaxation.Grid
open UniformReset
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : OrthonormalBasis (Fin 3) ℂ H)
local notation "Q" => (fun _ : Fin 3 => (1:ℝ)/3)

def spikeMass (i j : Fin 3) : ℝ := if j = i then 1/2 else 1/4

def spikeDensity (i : Fin 3) : Density (Fin 3) H where
  basis := e
  p := spikeMass i
  pos j := by unfold spikeMass; split <;> norm_num
  norm := by fin_cases i <;> norm_num [Fin.sum_univ_succ,spikeMass]

lemma spike_relative (i : Fin 3) :
    relative e (spikeDensity e i) Q = log (9/8) / 2 := by
  have hp (j) : 0 < (spikeDensity e i).p j := by
    change 0 < spikeMass i j
    unfold spikeMass
    split <;> norm_num
  rw [(spectral e (by norm_num : (0:ℝ) < 1/3)
    (by norm_num : ∑ _i : Fin 3, (1:ℝ)/3 = 1) _ hp).1]
  have hh : log ((1/2)/(1/3)) + log ((1/4)/(1/3)) = log (9/8) := by
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  fin_cases i <;> norm_num [entropy,spikeDensity,spikeMass,Fin.sum_univ_succ] at * <;>
    linarith only [hh]

def spikeTrial (i : Fin 3) : Trial e Q :=
  ⟨spikeDensity e i,fun j => by
    change 0 < spikeMass i j
    unfold spikeMass
    split <;> norm_num,
    by rw [spike_relative]; exact div_pos (log_pos (by norm_num)) (by norm_num)⟩

def spikeCharge := log 2 / 8 / (log (9/8) / 2)

lemma charge_strict : 2 * spikeCharge < 3 := by
  have h := log_lt_log (by norm_num : (0:ℝ) < 2)
    (by norm_num : (2:ℝ) < (9/8)^6)
  rw [log_pow] at h
  norm_num at h
  unfold spikeCharge
  rw [← mul_div_assoc,div_lt_iff₀ (div_pos (log_pos (by norm_num : (1:ℝ) < 9/8)) (by norm_num))]
  linarith

lemma spike_cost (i j k : Fin 3) :
    cost (spikeTrial e i) (j,k) =
      if j = k then 0 else if j = i ∨ k = i then spikeCharge else 0 := by
  have hw (a b) : weights e (spikeTrial e i).val a b = if a = b then 1 else 0 := by
    simp [weights,spikeTrial,spikeDensity,orthonormal_iff_ite.mp e.orthonormal,apply_ite]
  have hr : relative e (spikeTrial e i).val Q = log (9/8) / 2 := spike_relative e i
  have hp (a) : (spikeTrial e i).val.p a = spikeMass i a := rfl
  have hl : log ((1/2)/(1/3)) - log ((1/4)/(1/3)) = log 2 := by
    rw [← log_div (by norm_num) (by norm_num)]
    norm_num
  rw [cost_kernel,hr]
  simp only [hw,logRatio,hp,mul_ite,ite_mul,mul_zero,zero_mul,mul_one,
    sum_ite_eq,mem_univ,ite_true]
  by_cases he : j = k
  · subst k
    simp
  rw [ite_eq_right he]
  by_cases hj : j = i
  · have hk : k ≠ i := by grind
    rw [ite_eq_left (Or.inl hj)]
    simp only [spikeMass,ite_eq_right hk,ite_eq_left hj,spikeCharge]
    rw [hl]
    ring
  by_cases hk : k = i
  · rw [ite_eq_left (Or.inr hk)]
    simp only [spikeMass,ite_eq_right hj,ite_eq_left hk,spikeCharge]
    rw [← neg_sub (log ((1/2)/(1/3))),hl]
    ring
  simp [spikeMass,hj,hk]

lemma spike_average (j k : Fin 3) :
    (∑ i, cost (spikeTrial e i) (j,k)) =
      if j = k then 0 else 2 * spikeCharge := by
  fin_cases j <;> fin_cases k <;>
    norm_num [Fin.sum_univ_succ,spike_cost] <;> ring

end QuantumRelaxation.Grid
