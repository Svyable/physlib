/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.QubitOpen

/-!
# Direct construction of the uniform qubit table

At mesh 1/(n+1) the minimal rows are indexed by i from zero through n.
Their diagonal entries are i and their exchange entries are 2n+1-i.
The table is independent of the jump rates.
-/

@[expose] public section
open Finset
namespace QuantumRelaxation.Grid

def qubitRow (n i : ℕ) (k : Fin 2 × Fin 2) :=
  if k.1 = k.2 then i else 2*n+1-i

def qubitTable (n : ℕ) : CostTable (Fin 2) :=
  ⟨(range (n+1)).image (qubitRow n),
    ⟨_,mem_image_of_mem _ (mem_range.mpr (Nat.zero_lt_succ n))⟩⟩

lemma mesh_check (n : ℕ) (z : Cell (Fin 2)) :
    boxCheck (mesh n) z = true ↔
      n+1 ≤ exchangeCap z ∧ 2*n+1 ≤ diagonalCap z + exchangeCap z := by
  have hp : 0 < (n : ℚ)+1 := by positivity
  simp only [boxCheck,decide_eq_true_eq]
  unfold mesh
  have he : (1 : ℚ) < 1/(n+1) * exchangeCap z + 1/(n+1) ↔
      (n : ℚ) < exchangeCap z := by
    field_simp
    constructor <;> intro h <;> linarith
  rw [he]
  have hd : (2 : ℚ) < 1/(n+1) * diagonalCap z + 1/(n+1) +
      (1/(n+1) * exchangeCap z + 1/(n+1)) ↔
      2*(n : ℚ) < diagonalCap z + (exchangeCap z : ℚ) := by
    field_simp
    constructor <;> intro h <;> linarith
  rw [hd]
  norm_cast <;> omega

lemma row_feasible {n i : ℕ} (hi : i ≤ n) :
    boxCheck (mesh n) (qubitRow n i) = true := by
  rw [mesh_check]
  simp [exchangeCap,diagonalCap,qubitRow]
  omega

lemma row_dominates {n : ℕ} {z : Cell (Fin 2)} (hz : boxCheck (mesh n) z = true) :
    ∃ w ∈ (qubitTable n).rows, w ≤ z := by
  obtain ⟨h1,h2⟩ := (mesh_check n z).mp hz
  let i := min n (diagonalCap z)
  refine ⟨qubitRow n i,mem_image_of_mem _ (mem_range.mpr
    (Nat.lt_succ_of_le (min_le_left _ _))),?_⟩
  have hd : i ≤ diagonalCap z := min_le_right _ _
  have ho : 2*n+1-i ≤ exchangeCap z := by unfold i; omega
  unfold diagonalCap at hd
  unfold exchangeCap at ho
  rintro ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> simp [qubitRow] <;> omega

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : OrthonormalBasis (Fin 2) ℂ H)
local notation "Q" => (fun i => (Blindness.mass i : ℝ))

lemma qubit_valid (n : ℕ) : ValidTable e Q (mesh n) (qubitTable n) := by
  have hp (i) : 0 < Blindness.mass i := by norm_num [Blindness.mass]
  have hd : 0 < mesh n := by unfold mesh; positivity
  constructor
  · intro x
    obtain ⟨z,hz,hl⟩ := trial_box e hp hd x
    obtain ⟨w,hw,hle⟩ := row_dominates ((boxCheck_iff e hd z).mpr hz)
    have ha : 0 < (mesh n : ℝ) := by exact_mod_cast hd
    exact ⟨w,hw,fun k => (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (hle k)) ha.le).trans (hl k)⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  obtain ⟨x,hx⟩ := (boxCheck_iff e hd _).mp
    (row_feasible (Nat.le_of_lt_succ (mem_range.mp hi)))
  exact ⟨x,fun k => (hx k).le⟩

def qubitInterval (r : Fin 2 → Fin 2 → ℚ) (ε : ℚ) :=
  let n := precisionIndex r ε
  (tableLower (qubitTable n) (mesh n) r,tableUpper (qubitTable n) (mesh n) r)

lemma qubit_stop {r : Fin 2 → Fin 2 → ℚ} (hr : ∀ i j, 0 ≤ r i j)
    {ε : ℚ} (he : 0 < ε) :
    ((qubitInterval r ε).1 : ℝ) ≤ optimum e Q (realRates r) ∧
    optimum e Q (realRates r) ≤ ((qubitInterval r ε).2 : ℝ) ∧
    (qubitInterval r ε).2 - (qubitInterval r ε).1 < ε := by
  have hp (i) : 0 < Q i := by norm_num [Blindness.mass]
  have hn : ∑ i, Q i = 1 := by norm_num [Fin.sum_univ_two,Blindness.mass]
  exact precision_stop e hp hn (qubit_valid e) hr he le_rfl

end QuantumRelaxation.Grid
