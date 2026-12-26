/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.RationalCostCover

/-!
# Uniform additive approximation after rate-independent preprocessing

At mesh 1/(n+1), the endpoint separation is exactly the total intensity
divided by n+1. The table sequence exists nonconstructively. The stopping
index and both endpoint evaluations given the table are rational algorithms.
-/

@[expose] public section
open Finset Filter Topology
namespace QuantumRelaxation.Grid
variable {ι : Type*} [Fintype ι]

def mesh (n : ℕ) : ℚ := 1 / ((n : ℚ)+1)

/-- Sufficient index even when the budget vanishes. -/
def precisionIndex (r : ι → ι → ℚ) (ε : ℚ) := ⌊intensitySum r / ε⌋₊

lemma precision_width (T : CostTable ι) (r : ι → ι → ℚ) {ε : ℚ} (he : 0 < ε)
    {n : ℕ} (hn : precisionIndex r ε ≤ n) :
    tableUpper T (mesh n) r - tableLower T (mesh n) r < ε := by
  have h : intensitySum r / ε < (n : ℚ)+1 :=
    (Nat.lt_floor_add_one _).trans_le (add_le_add (Nat.cast_le.mpr hn) le_rfl)
  rw [div_lt_iff₀ he] at h
  rw [tableUpper,add_sub_cancel_left,mesh,div_mul_eq_mul_div,
    div_lt_iff₀ (by positivity : 0 < (n : ℚ)+1)]
  linarith

variable [Nontrivial ι] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : OrthonormalBasis ι ℂ H)
variable {q : ι → ℝ} (hq : ∀ i, 0 < q i) (hn : ∑ i, q i = 1)
include hq hn

/-- One sequence of finite integer tables works at every precision and for
all nonnegative rate matrices. No irreducibility or separation is required. -/
lemma universal_tables :
    ∃ T : ℕ → CostTable ι, ∀ n, ValidTable e q (mesh n) (T n) ∧
      IsAntichain (· ≤ ·) ((T n).rows : Set (Cell ι)) := by
  exact Classical.axiomOfChoice (fun n => table_exists e hq hn
    (show 0 < mesh n by unfold mesh; positivity))

lemma precision_stop {T : ℕ → CostTable ι} (hT : ∀ n, ValidTable e q (mesh n) (T n))
    {r : ι → ι → ℚ} (hr : ∀ i j, 0 ≤ r i j) {ε : ℚ} (he : 0 < ε)
    {n : ℕ} (hi : precisionIndex r ε ≤ n) :
    let L := tableLower (T n) (mesh n) r
    let U := tableUpper (T n) (mesh n) r
    (L : ℝ) ≤ optimum e q (realRates r) ∧ optimum e q (realRates r) ≤ (U : ℝ) ∧
      U - L < ε := by
  obtain ⟨hl,hu⟩ := table_sound e hq hn (hT n) hr
  exact ⟨hl,hu,precision_width _ _ he hi⟩

/-- The lower certificates converge from below. -/
lemma lower_converges {T : ℕ → CostTable ι} (hT : ∀ n, ValidTable e q (mesh n) (T n))
    {r : ι → ι → ℚ} (hr : ∀ i j, 0 ≤ r i j) :
    Tendsto (fun n => (tableLower (T n) (mesh n) r : ℝ)) atTop
      (𝓝 (optimum e q (realRates r))) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨a,ha,hb⟩ := exists_rat_btwn he
  have ha' : 0 < a := by exact_mod_cast ha
  filter_upwards [eventually_ge_atTop (precisionIndex r a)] with n hi
  obtain ⟨hl,hu,hw⟩ := precision_stop e hq hn hT hr ha' hi
  rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hl)]
  have hh : (tableUpper (T n) (mesh n) r : ℝ) - tableLower (T n) (mesh n) r < a :=
    by exact_mod_cast hw
  linarith only [hu,hh,hb]

/-- The unconditional existence statement separates finite data from the
proof of coverage. It does not assume a supplied sequence or a known gap. -/
lemma finite_precision {r : ι → ι → ℚ} (hr : ∀ i j, 0 ≤ r i j)
    {ε : ℚ} (he : 0 < ε) :
    let δ := mesh (precisionIndex r ε)
    ∃ T : CostTable ι, ValidTable e q δ T ∧
      (tableLower T δ r : ℝ) ≤ optimum e q (realRates r) ∧
      optimum e q (realRates r) ≤ (tableUpper T δ r : ℝ) ∧
      tableUpper T δ r - tableLower T δ r < ε := by
  obtain ⟨T,hT⟩ := universal_tables e hq hn
  exact ⟨_,(hT _).1,precision_stop e hq hn (fun n => (hT n).1) hr he le_rfl⟩

end QuantumRelaxation.Grid
