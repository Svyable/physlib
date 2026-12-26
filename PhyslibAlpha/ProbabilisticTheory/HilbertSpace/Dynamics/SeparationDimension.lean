/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.QubitOpen
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.QutritCounterexample

/-!
# Linear separation breaks between the uniform qubit and qutrit

For positive open upper boxes in two dimensions, at most two
coordinate evaluations suffice. In three dimensions even arbitrary
real linear functionals fail for one explicit cell.
-/

@[expose] public section
noncomputable section
open Finset
namespace QuantumRelaxation.Grid
open Qubit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def SeparatesCosts {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H)
    (q : ι → ℝ) (f : ι × ι → ℝ) :=
  ∃ (L : (ι × ι → ℝ) →ₗ[ℝ] ℝ) (b : ℝ),
    (∀ x : Trial e q, b ≤ L (cost x)) ∧ (∀ y, (∀ k, y k < f k) → L y < b)

def pick (k : Fin 2 × Fin 2) : (Fin 2 × Fin 2 → ℝ) →ₗ[ℝ] ℝ where
  toFun y := y k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (e : OrthonormalBasis (Fin 2) ℂ H)

lemma qubit_supports (x : Trial e half) :
    1 ≤ cost x (0,1) ∧ 2 ≤ cost x (0,0) + cost x (0,1) := by
  have hs (b : ℝ) (hb : 0 ≤ b) :
      sharp 1 b 0 < score (rates 1 b 0) x :=
    (lt_div_iff₀ x.property.2).mpr
      (strict_qubit e x.val one_pos hb le_rfl x.property.1 x.property.2)
  obtain ⟨_,he⟩ := qubit_symmetry e x
  have h1 := hs 0 le_rfl
  have h2 := hs 2 (by norm_num)
  norm_num [score_sum,Fintype.sum_prod_type,Fin.sum_univ_two,rates,sharp,← he] at h1 h2
  constructor <;> linarith

lemma qubit_linear_complete (f : Fin 2 × Fin 2 → ℝ) (hf : ∀ k, 0 < f k)
    (hempty : ¬ ∃ x : Trial e half, ∀ k, cost x k < f k) :
    SeparatesCosts e half f := by
  let D := min (f (0,0)) (f (1,1))
  let O := min (f (0,1)) (f (1,0))
  have hD : 0 < D := lt_min (hf _) (hf _)
  have hd : ∃ i, f i = D ∧ ∀ x : Trial e half, cost x i = cost x (0,0) := by
    rcases le_total (f (0,0)) (f (1,1)) with h | h
    · exact ⟨(0,0),(min_eq_left h).symm,fun _ => rfl⟩
    exact ⟨(1,1),(min_eq_right h).symm,fun x => (qubit_symmetry e x).1.symm⟩
  have ho : ∃ i, f i = O ∧ ∀ x : Trial e half, cost x i = cost x (0,1) := by
    rcases le_total (f (0,1)) (f (1,0)) with h | h
    · exact ⟨(0,1),(min_eq_left h).symm,fun _ => rfl⟩
    exact ⟨(1,0),(min_eq_right h).symm,fun x => (qubit_symmetry e x).2.symm⟩
  obtain ⟨i,hi,hi'⟩ := hd
  obtain ⟨j,hj,hj'⟩ := ho
  by_cases h : 1 < O
  · have ht : D + O ≤ 2 := by
      by_contra! hh
      obtain ⟨x,hx⟩ := box_sufficient e hD h hh
      apply hempty
      refine ⟨x,?_⟩
      rintro ⟨a,b⟩
      have ha := hx a b
      fin_cases a <;> fin_cases b <;> simp [D,O,lt_min_iff] at ha ⊢ <;> tauto
    refine ⟨pick i + pick j,2,fun x => ?_,fun y hy => ?_⟩
    · change 2 ≤ cost x i + cost x j
      rw [hi',hj']
      exact (qubit_supports e x).2
    change y i + y j < 2
    exact (add_lt_add ((hy i).trans_eq hi) ((hy j).trans_eq hj)).trans_le ht
  refine ⟨pick j,1,fun x => ?_,fun y hy => ((hy j).trans_eq hj).trans_le (le_of_not_gt h)⟩
  change 1 ≤ cost x j
  rw [hj']
  exact (qubit_supports e x).1

variable (g : OrthonormalBasis (Fin 3) ℂ H)
local notation "Q" => (fun _ : Fin 3 => (1:ℝ)/3)

lemma qutrit_failure :
    (¬ ∃ x : Trial g Q, ∀ k, cost x k < face (1/25) 1 k) ∧
      ¬ SeparatesCosts g Q (face (1/25) 1) := by
  refine ⟨empty_qutrit g,?_⟩
  rintro ⟨L,b,hx,hy⟩
  obtain ⟨y,h1,h2⟩ := no_linear_boundary g L b hx
  exact (hy y h1).not_ge h2

lemma separates_spec {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (q : ι → ℚ) (r : ι → ι → ℚ) (δ : ℚ) (z : Cell ι) (s : ι → ι → ℚ) :
    separates q r δ z s = true ↔
      (∀ i j, 0 ≤ s i j) ∧ (∀ i j, q i * s i j = q j * s j i) ∧
      (∀ i j, 0 < s i j → 0 < r i j) ∧ (∃ i j, 0 < s i j) ∧
      topValue s δ z ≤ multiscale q s := by
  rw [separates,decide_eq_true_eq]

include g in
lemma checker_failure (r s : Fin 3 → Fin 3 → ℚ) :
    separates thirds r (1/25) hiddenCell s = false := by
  rw [← Bool.not_eq_true,separates_spec]
  rintro ⟨hs,hb,_,⟨i,j,hij⟩,ht⟩
  have h := multiscale_sound g (q := thirds) (by intro k; norm_num [thirds]) hb
    (by norm_num [thirds]) hs
  have he : (fun i => (thirds i : ℝ)) = Q := by funext i; norm_num [thirds]
  rw [he] at h
  have hr (a b) : 0 ≤ (s a b : ℝ) := by exact_mod_cast hs a b
  have hh := exact_separator_fails g _ hr ⟨i,j,by exact_mod_cast hij⟩
  apply hh.not_ge
  apply le_trans _ h
  have hv := (show (topValue s (1/25) hiddenCell : ℝ) ≤ multiscale thirds s by exact_mod_cast ht)
  simpa only [topValue,Rat.cast_sum,Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,
    hidden_faces] using hv

end QuantumRelaxation.Grid
