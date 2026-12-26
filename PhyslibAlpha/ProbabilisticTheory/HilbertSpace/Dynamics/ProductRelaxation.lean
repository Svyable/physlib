/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.RationalSubdivision

/-!
# Exact product geometry of a uniform qutrit

The six coordinates are the three diagonal costs followed by edges
01, 12 and 02. The discriminant characterizes unrestricted real factors.
Actual spectral moments must satisfy additional constraints.
-/

@[expose] public section
namespace QuantumRelaxation.Grid
open PosPoly

lemma product_discriminant (A B C : ℝ) :
    (∃ a b c d : ℝ, A = a*c ∧ B = b*d ∧ C = (a+b)*(c+d)) ↔
      (A+B+C)^2 ≤ 2*(A^2+B^2+C^2) := by
  constructor
  · rintro ⟨a,b,c,d,rfl,rfl,rfl⟩
    linarith only [sq_nonneg (a*d-b*c)]
  intro h
  by_cases ha : A = 0
  · subst A
    exact ⟨0,1,C-B,B,by ring,by ring,by ring⟩
  let s := C-A-B
  have hd : 0 ≤ s^2-4*A*B := by unfold s; linarith only [h]
  let z := (s+Real.sqrt (s^2-4*A*B))/2
  have hz : z^2-s*z+A*B = 0 := by unfold z; linarith only [Real.sq_sqrt hd]
  refine ⟨A,z,1,(s-z)/A,by ring,?_,?_⟩
  · field_simp
    linarith only [hz]
  field_simp
  unfold s at *
  linarith only [hz]

abbrev P6 := PosPoly (Fin 6)
def squareP (p : P6) := PosPoly.times p p
def sumP (a b c : P6) := plus (plus a b) c
def twiceP (i : Fin 6) : P6 := PosPoly.times (num 2) (var i)
def pairP (i j : Fin 6) : P6 := plus (var i) (var j)

def productRule : P6 × P6 :=
  let a := twiceP 3
  let b := twiceP 4
  let c := twiceP 5
  let d := pairP 0 1
  let e := pairP 1 2
  let f := pairP 0 2
  let u := sumP a b c
  let v := sumP d e f
  (sumP (squareP u) (squareP v)
    (PosPoly.times (num 4) (sumP (PosPoly.times a d) (PosPoly.times b e) (PosPoly.times c f))),
   PosPoly.times (num 2) (sumP (PosPoly.times u v)
    (sumP (squareP a) (squareP b) (squareP c))
    (sumP (squareP d) (squareP e) (squareP f))))

def massRule : P6 × P6 :=
  (num 21, PosPoly.times (num 5) (plus (sumP (var 0) (var 1) (var 2))
    (sumP (twiceP 3) (twiceP 4) (twiceP 5))))

def productRules := [massRule,productRule]

set_option maxHeartbeats 1200000 in
lemma productRule_iff (y : Fin 6 → ℝ) :
    evalR y productRule.1 ≤ evalR y productRule.2 ↔
    ∃ a b c d : ℝ, 2*y 3-y 0-y 1 = a*c ∧ 2*y 4-y 1-y 2 = b*d ∧
      2*y 5-y 0-y 2 = (a+b)*(c+d) := by
  rw [product_discriminant]
  norm_num [productRule,squareP,sumP,twiceP,pairP,evalR]
  constructor <;> intro h <;> linarith only [h]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {e : OrthonormalBasis (Fin 3) ℂ H}
local notation "Q" => (fun _ : Fin 3 => (1:ℝ)/3)

def edgeSix : Fin 6 → Fin 3 × Fin 3 :=
  ![(0,0),(1,1),(2,2),(0,1),(1,2),(0,2)]

noncomputable def six (x : Trial e Q) (i : Fin 6) := cost x (edgeSix i)

lemma six_models (x : Trial e Q) : models productRules (six x) := by
  intro p hp
  simp [productRules] at hp
  rcases hp with rfl|rfl
  · have h := three_total x
    rw [Fintype.sum_prod_type] at h
    norm_num [Fin.sum_univ_succ] at h
    norm_num [massRule,sumP,twiceP,evalR,six,edgeSix]
    linarith only [h,cost_symmetric x 1 0,cost_symmetric x 2 0,cost_symmetric x 2 1]
  apply (productRule_iff _).mpr
  let l := fun i => moment x i (logRatio x)
  refine ⟨axis x 0-axis x 1,axis x 1-axis x 2,l 0-l 1,l 1-l 2,
    cost_product x 0 1,cost_product x 1 2,?_⟩
  rw [sub_add_sub_cancel,sub_add_sub_cancel]
  exact cost_product x 0 2

lemma six_nonneg (x : Trial e Q) : 0 ≤ six x :=
  fun i => cost_nonneg (q := Q) (by intro j; norm_num) x (edgeSix i)

def boxRejected (D O : ℚ) (n : ℕ) :=
  decide (4*O + 5*D ≤ 21/5) ||
    excluded productRules ![D,D,D,O,O,O] n

lemma boxRejected_sound (x : Trial e Q) {D O : ℚ} {n : ℕ}
    (h : boxRejected D O n = true) : ¬ ∀ k, cost x k < face D O k := by
  intro hx
  simp only [boxRejected,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with h|h
  · have hr := (Rat.cast_le.mpr h : ((4*O+5*D : ℚ) : ℝ) ≤ ((21/5 : ℚ) : ℝ))
    push_cast at hr
    exact (three_box_bound x hx).not_ge hr
  apply subdivision_iff.mp ⟨n,h⟩
  refine ⟨six x,⟨six_nonneg x,?_⟩,six_models x⟩
  intro i
  have hi := (hx (edgeSix i)).le
  change six x i ≤ ((![(D : ℚ),D,D,O,O,O] i : ℚ) : ℝ)
  fin_cases i <;> simpa [six,edgeSix,face] using hi

lemma nonlinear_gain (g : OrthonormalBasis (Fin 3) ℂ H) :
    boxRejected (1/25) 1 0 = true ∧ ¬ SeparatesCosts g Q (face (1/25) 1) := by
  refine ⟨?_, (qutrit_failure g).2⟩
  rw [boxRejected,Bool.or_eq_true]
  left
  rw [decide_eq_true_eq]
  norm_num

end QuantumRelaxation.Grid
