/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.CostGeometry
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.ResetCompactness

/-!
# A nonlinear obstruction for qutrit cost boxes

The uniform reset lower bound controls the sum of all nine costs.
The product obstruction bounds this same sum from above in a box,
including for non-diagonal density matrices.
-/

@[expose] public section
noncomputable section
open Finset Real
namespace QuantumRelaxation.Grid
open UniformReset
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {e : OrthonormalBasis (Fin 3) ℂ H}
local notation "Q" => (fun _ : Fin 3 => (1:ℝ)/3)

lemma three_total (x : Trial e Q) :
    21/5 ≤ ∑ k : Fin 3 × Fin 3, cost x k := by
  have hu : (0:ℝ) < 1/3 := by norm_num
  have hn : ∑ _i : Fin 3, (1:ℝ)/3 = 1 := by norm_num
  have hc (i) : log (x.val.p i / (1/3)) ≤ 3/2 := by
    have hx := eigen_le x.val i
    have hp := x.property.1 i
    have h := log_le_log (show 0 < x.val.p i / (1/3) by positivity)
      (show x.val.p i / (1/3) ≤ (7/4)^2 by linarith)
    rw [log_pow] at h
    norm_num at h
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 7/4)]
  have h : (7:ℝ)/5 ≤ score (refresh Q) x := by
    rw [score,le_div_iff₀ x.property.2]
    obtain ⟨hd,hi⟩ := spectral e hu hn x.val x.property.1
    rw [hd,hi]
    have hh := local_bound hu hn _ x.property.1 x.val.norm (by norm_num : (0:ℝ) < 3/2) hc
    linarith only [hh]
  rw [score_sum] at h
  change 7/5 ≤ ∑ k : Fin 3 × Fin 3, 1/3 * cost x k at h
  rw [← mul_sum] at h
  linarith

def face (D O : ℝ) (k : Fin 3 × Fin 3) := if k.1 = k.2 then D else O

set_option maxHeartbeats 800000 in
lemma three_box_bound (x : Trial e Q) {D O : ℝ}
    (h : ∀ k, cost x k < face D O k) : 21/5 < 4*O + 5*D := by
  have hs : 21/5 ≤ cost x (0,0) + cost x (1,1) + cost x (2,2) +
      2*(cost x (0,1) + cost x (1,2) + cost x (0,2)) := by
    have he : (∑ k : Fin 3 × Fin 3, cost x k) =
        cost x (0,0) + cost x (1,1) + cost x (2,2) +
          2*(cost x (0,1) + cost x (1,2) + cost x (0,2)) := by
      rw [Fintype.sum_prod_type]
      norm_num [Fin.sum_univ_succ]
      linarith only [cost_symmetric x 1 0,cost_symmetric x 2 0,cost_symmetric x 2 1]
    exact (three_total x).trans_eq he
  have hd (i) : cost x (i,i) < D := by simpa [face] using h (i,i)
  have h01 : cost x (0,1) < O := by simpa [face] using h (0,1)
  have h12 : cost x (1,2) < O := by simpa [face] using h (1,2)
  have h02 : cost x (0,2) < O := by simpa [face] using h (0,2)
  let p := axis x
  let l := fun i => moment x i (logRatio x)
  have ho := product_obstruction (p 0-p 1) (p 1-p 2) (l 0-l 1) (l 1-l 2)
  rw [sub_add_sub_cancel,sub_add_sub_cancel] at ho
  unfold p l at ho
  rw [← cost_product,← cost_product,← cost_product] at ho
  rcases ho with h'|h'|h'|h'|h'|h' <;>
    linarith only [hs,h',hd 0,hd 1,hd 2,h01,h12,h02]

end QuantumRelaxation.Grid
