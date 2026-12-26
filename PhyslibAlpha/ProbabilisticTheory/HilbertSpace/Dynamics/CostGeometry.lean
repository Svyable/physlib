/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.BoxSeparation

/-!
# Geometry of the directed costs at uniform equilibrium

After subtracting the two diagonal contributions the cost of a jump
is the product of differences of two real observables. Three such
products cannot be the sides of a strict triangle.
-/

@[expose] public section
noncomputable section
open Finset Real
namespace QuantumRelaxation.Grid
variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {e : OrthonormalBasis ι ℂ H} {u : ℝ}
local notation "Q" => (fun _ : ι => u)

def moment (x : Trial e Q) (i : ι) (f : ι → ℝ) :=
  ∑ a, weights e x.val i a * f a

def logRatio (x : Trial e Q) (a : ι) := log (x.val.p a / u)

lemma cost_kernel (x : Trial e Q) (i j : ι) :
    cost x (i,j) = (∑ a, ∑ b, u * weights e x.val i a * weights e x.val j b *
      ((x.val.p a / u - x.val.p b / u) * (logRatio x a - logRatio x b))) / 2 /
        relative e x.val Q := by
  classical
  unfold cost dissipation ReversibleFlow.production
  simp only [Fintype.sum_prod_type,conductance,ReversibleFlow.Overlap.edge,ratio,logRatio]
  simp [Prod.mk.injEq,ite_and,mul_ite,ite_mul]

lemma cost_moments (x : Trial e Q) (i j : ι) :
    let p := fun a => x.val.p a / u
    let l := logRatio x
    let h := fun a => p a * l a
    cost x (i,j) = u * (moment x i h + moment x j h -
      moment x i p * moment x j l - moment x i l * moment x j p) / 2 /
      relative e x.val Q := by
  intro p l h
  rw [cost_kernel]
  have hm (a) : (∑ b, u * weights e x.val i a * weights e x.val j b *
      ((p a - p b) * (l a - l b))) =
      u * (weights e x.val i a * h a + weights e x.val i a * moment x j h -
        weights e x.val i a * p a * moment x j l -
        weights e x.val i a * l a * moment x j p) := by
    have he : weights e x.val i a * h a =
        ∑ b, weights e x.val j b * (weights e x.val i a * h a) := by
      rw [← sum_mul,rows,one_mul]
    rw [he]
    simp only [moment,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun b _ => ?_
    unfold h
    ring
  change (∑ a, ∑ b, u * weights e x.val i a * weights e x.val j b *
    ((p a - p b) * (l a - l b))) / 2 / _ = _
  simp only [hm,← mul_sum,sum_sub_distrib,sum_add_distrib,← sum_mul,rows,one_mul]
  rfl

def axis (x : Trial e Q) (i : ι) :=
  u * moment x i (fun a => x.val.p a / u) / relative e x.val Q

lemma cost_product (x : Trial e Q) (i j : ι) :
    2 * cost x (i,j) - cost x (i,i) - cost x (j,j) =
      (axis x i - axis x j) * (moment x i (logRatio x) - moment x j (logRatio x)) := by
  simp only [cost_moments,axis]
  ring

lemma cost_symmetric (x : Trial e Q) (i j : ι) : cost x (i,j) = cost x (j,i) := by
  linarith only [cost_product x i j,cost_product x j i]

/-- One of the three products is at least the sum of the other two,
or one of the three is nonpositive. -/
lemma product_obstruction (a b c d : ℝ) :
    a*c ≤ 0 ∨ b*d ≤ 0 ∨ (a+b)*(c+d) ≤ 0 ∨
    a*c + b*d ≤ (a+b)*(c+d) ∨
    a*c + (a+b)*(c+d) ≤ b*d ∨ b*d + (a+b)*(c+d) ≤ a*c := by
  by_contra! h
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
  have h8 : -(a*d+b*c) < 2*(a*c) := by linarith
  have h9 : -(a*d+b*c) < 2*(b*d) := by linarith
  have h10 : 0 < -(a*d+b*c) := by linarith
  have hh := (mul_lt_mul_of_pos_right h8 h10).trans (mul_lt_mul_of_pos_left h9 (by linarith))
  linarith only [hh,sq_nonneg (a*d-b*c)]

end QuantumRelaxation.Grid
