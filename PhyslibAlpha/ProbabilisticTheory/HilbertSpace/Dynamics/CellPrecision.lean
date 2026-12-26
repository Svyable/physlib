/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.CellSearch

/-!
# Eventual exact output and the stopping condition

Every emitted row has a witness. Coverage of a proposed table is equivalent
to the absence of a missed box at every finite depth. The executable stream
stabilizes to a correct interval, without an effective test for the last change.
-/

@[expose] public section
open Finset Filter
namespace QuantumRelaxation.Grid
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

/-- A finite refutation of coverage. -/
def misses (q : ι → ℚ) (δ : ℚ) (s : Finset (Cell ι)) (n : ℕ) :=
  decide (∃ z ∈ seen q δ n, ∀ w ∈ s, ¬ w ≤ z)

/-- An empty search result has no numerical interpretation. -/
def searchTable (q : ι → ℚ) (δ : ℚ) (n : ℕ) : Option (CostTable ι) :=
  if h : (frontier q δ n).Nonempty then some ⟨_,h⟩ else none

def searchInterval (q : ι → ℚ) (r : ι → ι → ℚ) (ε : ℚ) (n : ℕ) :=
  let δ := mesh (precisionIndex r ε)
  (searchTable q δ n).map fun T => (tableLower T δ r,tableUpper T δ r)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : OrthonormalBasis ι ℂ H)
variable {q : ι → ℚ} {δ : ℚ} (hq : ∀ i, 0 < q i) (hd : 0 < δ)
local notation "Q" => (fun i => (q i : ℝ))

include hq hd in
omit [DecidableEq ι] [Nontrivial ι] in
lemma trial_box (x : Trial e Q) :
    ∃ z ∈ feasible e q δ, ∀ k, (δ : ℝ) * z k ≤ cost x k := by
  have hp (i) : 0 < (q i : ℝ) := by exact_mod_cast hq i
  have hδ : 0 < (δ : ℝ) := by exact_mod_cast hd
  let z : Cell ι := fun k => ⌊cost x k / (δ : ℝ)⌋₊
  refine ⟨z,⟨x,fun k => ?_⟩,fun k => ?_⟩
  · have hh : cost x k / (δ : ℝ) < (z k : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hδ] at hh
    linarith
  rw [mul_comm,← le_div_iff₀ hδ]
  exact Nat.floor_le (div_nonneg (cost_nonneg hp x k) hδ.le)

include hq hd in
lemma no_misses (s : Finset (Cell ι)) :
    (∀ n, misses q δ s n = false) ↔
      ∀ x : Trial e Q, ∃ w ∈ s, ∀ k, (δ : ℝ) * w k ≤ cost x k := by
  have hδ : 0 < (δ : ℝ) := by exact_mod_cast hd
  constructor
  · intro h x
    obtain ⟨z,hz,hl⟩ := trial_box e hq hd x
    obtain ⟨n,hn⟩ := (seen_complete e hq hd hz).exists
    have hh : ∃ w ∈ s, w ≤ z := by
      by_contra! hf
      have hm : misses q δ s n = true := by
        rw [misses,decide_eq_true_eq]
        exact ⟨z,hn,hf⟩
      exact Bool.false_ne_true ((h n).symm.trans hm)
    obtain ⟨w,hw,hle⟩ := hh
    exact ⟨w,hw,fun k => (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (hle k)) hδ.le).trans (hl k)⟩
  intro h n
  rw [← Bool.not_eq_true,misses,decide_eq_true_eq]
  rintro ⟨z,hz,hm⟩
  obtain ⟨x,hx⟩ := seen_sound e hq hd hz
  obtain ⟨w,hw,hl⟩ := h x
  apply hm w hw
  intro k
  by_contra! hgt
  have hh : (z k : ℝ) + 1 ≤ w k := by exact_mod_cast Nat.succ_le_of_lt hgt
  linarith only [hl k,hx k,mul_le_mul_of_nonneg_left hh hδ.le]

include hq hd in
lemma output_valid_iff {n : ℕ} {T : CostTable ι} (ht : searchTable q δ n = some T) :
    ValidTable e Q δ T ↔ ∀ j, misses q δ T.rows j = false := by
  rw [no_misses e hq hd]
  refine ⟨fun h => h.covers,fun h => ⟨h,?_⟩⟩
  have he : T.rows = frontier q δ n := by
    unfold searchTable at ht
    split at ht
    · rw [← Option.some.inj ht]
    contradiction
  intro z hz
  rw [he] at hz
  obtain ⟨x,hx⟩ := seen_sound e hq hd (n := n) (z := z) (mem_filter.mp hz).1
  exact ⟨x,fun k => (hx k).le⟩

variable (hn : ∑ i, q i = 1)
include hq hn

include hd in
lemma eventually_valid :
    ∃ T : CostTable ι, ValidTable e Q δ T ∧ ∀ᶠ n in atTop, searchTable q δ n = some T := by
  have hp (i) : 0 < (q i : ℝ) := by exact_mod_cast hq i
  have hs : ∑ i, (q i : ℝ) = 1 := by exact_mod_cast hn
  obtain ⟨x⟩ := trial_exists e hp hs
  obtain ⟨z,hz,_⟩ := trial_box e hq hd x
  obtain ⟨w,hw,_⟩ := corner_below e q δ hz
  let S := (corners_finite e q δ).toFinset
  let T : CostTable ι := ⟨S,⟨w,(corners_finite e q δ).mem_toFinset.mpr hw⟩⟩
  have he : (T.rows : Set (Cell ι)) = corners e q δ := by simp [T,S]
  have hh : ∀ᶠ n in atTop, searchTable q δ n = some T := by
    filter_upwards [frontier_exact e hq hd] with n hf
    have hrows : frontier q δ n = T.rows := Finset.coe_injective (hf.trans he.symm)
    unfold searchTable
    simp [hrows,T.inhabited]
  refine ⟨T,?_,hh⟩
  obtain ⟨n,hout⟩ := hh.exists
  rw [output_valid_iff e hq hd hout]
  intro j
  rw [← Bool.not_eq_true,misses,decide_eq_true_eq]
  rintro ⟨u,hu,hmiss⟩
  obtain ⟨v,hv,hle⟩ := corner_below e q δ (seen_sound e hq hd hu)
  exact hmiss v (show v ∈ (T.rows : Set (Cell ι)) by rw [he]; exact hv) hle

lemma interval_limit {r : ι → ι → ℚ} (hr : ∀ i j, 0 ≤ r i j) {ε : ℚ} (he : 0 < ε) :
    ∃ l u : ℚ, (l : ℝ) ≤ optimum e Q (realRates r) ∧
      optimum e Q (realRates r) ≤ (u : ℝ) ∧ u - l < ε ∧
      ∀ᶠ n in atTop, searchInterval q r ε n = some (l,u) := by
  have hm : 0 < mesh (precisionIndex r ε) := by unfold mesh; positivity
  obtain ⟨T,hT,hout⟩ := eventually_valid e hq hm hn
  have hp (i) : 0 < (q i : ℝ) := by exact_mod_cast hq i
  have hs : ∑ i, (q i : ℝ) = 1 := by exact_mod_cast hn
  obtain ⟨hl,hu⟩ := table_sound e hp hs hT hr
  refine ⟨_,_,hl,hu,precision_width T r he le_rfl,?_⟩
  filter_upwards [hout] with n h
  simp [searchInterval,h]

end QuantumRelaxation.Grid
