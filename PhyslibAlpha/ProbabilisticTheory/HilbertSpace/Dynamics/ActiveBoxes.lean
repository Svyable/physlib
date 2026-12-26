/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.CellPrecision

/-!
# Finite active-coordinate reduction for arbitrary networks

A trial beating t must lie below t divided by each positive rate on
that coordinate. Project away the remaining coordinates. Only finitely
many open boxes can matter. The gap between necessity and sufficiency
is at most the mesh times total intensity.
-/

@[expose] public section
open Finset
namespace QuantumRelaxation.Grid
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

def activeBoxes (r : ι → ι → ℚ) (δ t : ℚ) :=
  (Fintype.piFinset fun k : ι × ι =>
    range (⌊t / (r k.1 k.2 * δ)⌋₊ + 1)).filter fun z => rowValue δ r z < t

def topValue (r : ι → ι → ℚ) (δ : ℚ) (z : Cell ι) :=
  ∑ k : ι × ι, r k.1 k.2 * (δ * z k + δ)

omit [DecidableEq ι] [Nontrivial ι] in
lemma top_eq (r : ι → ι → ℚ) (δ : ℚ) (z : Cell ι) :
    topValue r δ z = rowValue δ r z + δ * intensitySum r := by
  simp only [topValue,rowValue,intensitySum,mul_add,sum_add_distrib,mul_sum,mul_comm δ]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : OrthonormalBasis ι ℂ H) (q : ι → ℚ)
local notation "Q" => (fun i => (q i : ℝ))

def OccupiedOn (r : ι → ι → ℚ) (δ : ℚ) (z : Cell ι) :=
  ∃ x : Trial e Q, ∀ k : ι × ι, 0 < r k.1 k.2 → cost x k < (δ : ℝ) * z k + δ

variable {q} {r : ι → ι → ℚ} {δ t : ℚ}
variable (hq : ∀ i, 0 < q i) (hn : ∑ i, q i = 1) (hr : ∀ i j, 0 ≤ r i j)

include hq hr in
omit [DecidableEq ι] [Nontrivial ι] in
lemma occupied_upper {z : Cell ι} (hz : OccupiedOn e q r δ z) :
    optimum e Q (realRates r) ≤ (topValue r δ z : ℝ) := by
  obtain ⟨x,hx⟩ := hz
  have hp (i) : 0 < (q i : ℝ) := by exact_mod_cast hq i
  have hu (i j) : 0 ≤ realRates r i j := by unfold realRates; exact_mod_cast hr i j
  apply le_trans (score_bound hp hu x)
  rw [score_sum,topValue,Rat.cast_sum]
  refine sum_le_sum fun k _ => ?_
  rw [Rat.cast_mul,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast]
  rcases (hr k.1 k.2).eq_or_lt with h | h
  · simp [realRates,← h]
  exact mul_le_mul_of_nonneg_left (hx k h).le (hu _ _)

include hq hn hr in
omit [DecidableEq ι] in
lemma lower_of_exclusion (hd : 0 < δ)
    (hex : ∀ z ∈ activeBoxes r δ t, ¬ OccupiedOn e q r δ z) :
    (t : ℝ) ≤ optimum e Q (realRates r) := by
  have hp (i) : 0 < (q i : ℝ) := by exact_mod_cast hq i
  have hs : ∑ i, (q i : ℝ) = 1 := by exact_mod_cast hn
  have := trial_exists e hp hs
  apply le_ciInf
  intro x
  by_contra! hx
  let v : Cell ι := fun k => ⌊cost x k / (δ : ℝ)⌋₊
  let z : Cell ι := fun k => if 0 < r k.1 k.2 then v k else 0
  have hd' : 0 < (δ : ℝ) := by exact_mod_cast hd
  have hrow : rowValue δ r z < t := by
    refine Rat.cast_lt.mp (show (rowValue δ r z : ℝ) < (t : ℝ) from ?_)
    apply lt_of_le_of_lt _ hx
    rw [score_sum,rowValue,Rat.cast_sum]
    refine sum_le_sum fun k _ => ?_
    rw [Rat.cast_mul,Rat.cast_mul,Rat.cast_natCast]
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ (r k.1 k.2 : ℝ) by exact_mod_cast hr _ _)
    unfold z
    split
    · rw [mul_comm,← le_div_iff₀ hd']
      exact Nat.floor_le (div_nonneg (cost_nonneg hp x k) hd'.le)
    simp [cost_nonneg hp x k]
  apply hex z
  · refine mem_filter.mpr ⟨?_,hrow⟩
    simp only [Fintype.mem_piFinset,mem_range]
    intro k
    by_cases hk : 0 < r k.1 k.2
    · apply Nat.lt_succ_of_le
      apply Nat.le_floor
      rw [le_div_iff₀ (mul_pos hk hd)]
      have hle : r k.1 k.2 * (δ * z k) ≤ rowValue δ r z :=
        single_le_sum (f := fun j : ι × ι => r j.1 j.2 * (δ * z j))
          (fun j _ => mul_nonneg (hr _ _) (by positivity)) (mem_univ k)
      linarith only [hle,hrow]
    simp [z,hk]
  refine ⟨x,fun k hk => ?_⟩
  have hh : cost x k / (δ : ℝ) < (v k : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [div_lt_iff₀ hd'] at hh
  simp only [z,hk,ite_true]
  linarith

include hq hr in
omit [DecidableEq ι] [Nontrivial ι] in
lemma exclusion_of_margin
    (h : ((t + δ * intensitySum r : ℚ) : ℝ) ≤ optimum e Q (realRates r)) :
    ∀ z ∈ activeBoxes r δ t, ¬ OccupiedOn e q r δ z := by
  intro z hz ho
  have hu := h.trans (occupied_upper e hq hr ho)
  rw [top_eq,Rat.cast_le] at hu
  linarith only [hu,(mem_filter.mp hz).2]

end QuantumRelaxation.Grid
