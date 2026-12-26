/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.CalibratedStopping

/-!
# Integer lower certificates for quantum entropy decay

Round each unit jump cost down on the same mesh. The minimal occupied
cells form a finite antichain independent of the rates. A table with
proofs of coverage and occupancy gives two rational endpoints. Evaluation
is executable. The proof of existence of the table uses Dickson's lemma.
-/

@[expose] public section
open Finset Filter
namespace QuantumRelaxation.Grid
variable {ι : Type*} [Fintype ι]

/-- Lower corners in integer mesh units, one coordinate per directed jump. -/
abbrev Cell (ι : Type*) := ι × ι → ℕ

/-- Only the finite data are needed to evaluate a certificate. -/
structure CostTable (ι : Type*) where
  rows : Finset (Cell ι)
  inhabited : rows.Nonempty

def rowValue (δ : ℚ) (r : ι → ι → ℚ) (z : Cell ι) :=
  ∑ k : ι × ι, r k.1 k.2 * (δ * z k)

def tableLower (T : CostTable ι) (δ : ℚ) (r : ι → ι → ℚ) :=
  (T.rows.image (rowValue δ r)).min' (T.inhabited.image _)

def intensitySum (r : ι → ι → ℚ) := ∑ k : ι × ι, r k.1 k.2

def tableUpper (T : CostTable ι) (δ : ℚ) (r : ι → ι → ℚ) :=
  tableLower T δ r + δ * intensitySum r

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : OrthonormalBasis ι ℂ H) (q : ι → ℝ)

/-- The proof obligations contain no rate matrix or unknown optimum. -/
structure ValidTable (δ : ℚ) (T : CostTable ι) : Prop where
  covers : ∀ x : Trial e q, ∃ z ∈ T.rows, ∀ k, (δ : ℝ) * z k ≤ cost x k
  occupied : ∀ z ∈ T.rows, ∃ x : Trial e q, ∀ k, cost x k ≤ (δ : ℝ) * z k + δ

variable [Nontrivial ι] {q} (hq : ∀ i, 0 < q i) (hn : ∑ i, q i = 1)
include hq hn in
lemma table_exists {δ : ℚ} (hd : 0 < δ) :
    ∃ T : CostTable ι, ValidTable e q δ T ∧ IsAntichain (· ≤ ·) (T.rows : Set (Cell ι)) := by
  classical
  have hp : 0 < (δ : ℝ) := by exact_mod_cast hd
  let v : Trial e q → Cell ι := fun x k => ⌊cost x k / (δ : ℝ)⌋₊
  let S := {z | Minimal (· ∈ Set.range v) z}
  have ha : IsAntichain (· ≤ ·) S := by
    intro x hx y hy hne hxy
    exact hne (le_antisymm hxy (hy.2 hx.1 hxy))
  have hs : S.Finite := ha.finite_of_partiallyWellOrderedOn
    (Set.isPWO_of_wellQuasiOrderedLE S)
  have hm (x : Trial e q) : ∃ z ∈ S, z ≤ v x := by
    obtain ⟨z,hz,hmin⟩ := (Set.isPWO_of_wellQuasiOrderedLE (Set.range v)).exists_le_minimal
      (Set.mem_range_self x)
    exact ⟨z,hmin,hz⟩
  obtain ⟨x⟩ := trial_exists e hq hn
  obtain ⟨z,hz,_⟩ := hm x
  let T : CostTable ι := ⟨hs.toFinset,⟨z,hs.mem_toFinset.mpr hz⟩⟩
  refine ⟨T,⟨?_,?_⟩,by simpa [T] using ha⟩
  · intro y
    obtain ⟨w,hw,hl⟩ := hm y
    refine ⟨w,hs.mem_toFinset.mpr hw,fun k => ?_⟩
    rw [mul_comm,← le_div_iff₀ hp]
    exact (Nat.cast_le.mpr (hl k)).trans
      (Nat.floor_le (div_nonneg (cost_nonneg hq y k) hp.le))
  intro w hw
  obtain ⟨y,rfl⟩ := (show w ∈ S from hs.mem_toFinset.mp hw).1
  refine ⟨y,fun k => ?_⟩
  have h : cost y k / (δ : ℝ) < (v y k : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [div_lt_iff₀ hp] at h
  linarith

include hq hn in
lemma table_sound {δ : ℚ} {T : CostTable ι} (h : ValidTable e q δ T)
    {r : ι → ι → ℚ} (hr : ∀ i j, 0 ≤ r i j) :
    (tableLower T δ r : ℝ) ≤ optimum e q (realRates r) ∧
      optimum e q (realRates r) ≤ (tableUpper T δ r : ℝ) := by
  have hp (i j) : 0 ≤ realRates r i j := by unfold realRates; exact_mod_cast hr i j
  have := trial_exists e hq hn
  constructor
  · apply le_ciInf
    intro x
    obtain ⟨z,hz,hl⟩ := h.covers x
    have hh : tableLower T δ r ≤ rowValue δ r z := min'_le _ _ (mem_image_of_mem _ hz)
    apply le_trans (Rat.cast_le.mpr hh)
    rw [score_sum,rowValue,Rat.cast_sum]
    refine sum_le_sum fun k _ => ?_
    rw [Rat.cast_mul,Rat.cast_mul,Rat.cast_natCast]
    exact mul_le_mul_of_nonneg_left (hl k) (hp _ _)
  obtain ⟨z,hz,he⟩ := mem_image.mp (show tableLower T δ r ∈ T.rows.image (rowValue δ r)
    from min'_mem _ _)
  obtain ⟨x,hx⟩ := h.occupied z hz
  apply le_trans (score_bound hq hp x)
  rw [tableUpper,← he,score_sum,rowValue,intensitySum,mul_sum,← sum_add_distrib,Rat.cast_sum]
  refine sum_le_sum fun k _ => ?_
  simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_natCast]
  simpa only [realRates,mul_add,mul_comm (δ : ℝ)] using
    mul_le_mul_of_nonneg_left (hx k) (hp k.1 k.2)

end QuantumRelaxation.Grid
