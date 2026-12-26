/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.PrecisionTables

/-!
# Exact directed comparisons

A coordinate of a cost cell involves a single directed jump. Its rate
matrix need not satisfy detailed balance. Pair each edge with its transpose
inside the production sum before clearing logarithmic denominators.
-/

@[expose] public section
open Finset Real ReversibleFlow ReversibleFlow.Overlap
namespace QuantumRelaxation.Grid
variable {ι : Type*} [Fintype ι]

lemma directed_pairing (c : ι → ι → ℝ) (u v : ι → ℝ) :
    production c u v = ∑ i, (∑ j, (c i j + c j i) * (u i - u j) / 2) * v i := by
  have h : ∑ i, ∑ j, c i j * (u i - u j) * v j =
      ∑ i, ∑ j, c j i * (u j - u i) * v i := sum_comm
  unfold production
  have he (i j) : c i j * ((u i - u j) * (v i - v j)) =
      c i j * (u i - u j) * v i - c i j * (u i - u j) * v j := by ring
  simp only [he,sum_sub_distrib]
  rw [h,← sum_sub_distrib,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib,sum_mul,sum_mul]
  exact sum_congr rfl fun j _ => by ring

variable [DecidableEq ι]

def jumpWeight (q : ι → ℚ) (r : ι → ι → ℚ) (c : Code ι) (x y : ι × ι) :=
  q x.1 * r x.1 y.1 * overlap c x.1 x.2 * overlap c y.1 y.2

def directedCoeff (q : ι → ℚ) (r : ι → ι → ℚ) (t : ℚ) (c : Code ι) (x : ι × ι) :=
  (∑ y, (jumpWeight q r c x y + jumpWeight q r c y x) *
    (densityRatio q c x - densityRatio q c y) / 2) -
    t * (q x.1 * overlap c x.1 x.2 * densityRatio q c x)

def directedPass (q : ι → ℚ) (r : ι → ι → ℚ) (t : ℚ) (c : Code ι) :=
  decide (1 ≤ certificate (directedCoeff q r t c) (densityRatio q c))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : OrthonormalBasis ι ℂ H) [Nonempty ι]

lemma directed_iff (q : ι → ℚ) (r : ι → ι → ℚ) (a : ℚ) (c : Code ι)
    (hq : ∀ i, 0 < q i) :
    directedPass q r a c = true ↔
      (a : ℝ) * relative e (state e c) (fun i => q i) ≤
        dissipation e (state e c) (fun i => q i) (fun i j => r i j) := by
  let Q := fun i => (q i : ℝ)
  let R := fun i j => (r i j : ℝ)
  let ρ := state e c
  have hq' (i) : 0 < Q i := by unfold Q; exact_mod_cast hq i
  have he (x) : (densityRatio q c x : ℝ) = ratio ρ Q x := by
    rw [densityRatio,Rat.cast_div,probability_correct e]
    rfl
  have hp (x) : 0 < densityRatio q c x := by
    have h : 0 < (densityRatio q c x : ℝ) := by
      rw [he]
      exact div_pos (state_pos e c _) (hq' _)
    exact_mod_cast h
  have hw (x y) : (jumpWeight q r c x y : ℝ) = conductance e ρ Q R x y := by
    simp only [jumpWeight,Rat.cast_mul,overlap_correct e]
    rfl
  rw [directedPass,decide_eq_true_eq,certificate_iff _ _ hp]
  conv_rhs => rw [← sub_nonneg]
  change _ ↔ 0 ≤ dissipation e ρ Q R - a * relative e ρ Q
  rw [relative_lift e ρ hq' (state_pos e c),dissipation,directed_pairing,
    mul_sum,← sum_sub_distrib]
  apply iff_of_eq
  apply congrArg (fun z : ℝ => 0 ≤ z)
  refine sum_congr rfl fun x _ => ?_
  simp only [directedCoeff,Rat.cast_sub,Rat.cast_mul,Rat.cast_sum,Rat.cast_div,
    Rat.cast_add,Rat.cast_ofNat,hw,he,overlap_correct e]
  rw [sub_mul,mul_assoc (a : ℝ)]
  rfl

/-- A single coordinate of the cost vector. -/
def singleRate (k : ι × ι) (i j : ι) : ℚ := if (i,j) = k then 1 else 0

/-- Strict upper faces permit rational approximation of a trial. -/
def belowCell (q : ι → ℚ) (δ : ℚ) (z : Cell ι) (c : Code ι) :=
  decide (∀ k, directedPass q (singleRate k) (δ * z k + δ) c = false)

lemma below_iff (q : ι → ℚ) (hq : ∀ i, 0 < q i) (δ : ℚ) (hd' : 0 < δ) (z : Cell ι) (c : Code ι) :
    belowCell q δ z c = true ↔ ∃ x : Trial e (fun i => q i), x.val = state e c ∧
      ∀ k, cost x k < (δ : ℝ) * z k + δ := by
  rw [belowCell,decide_eq_true_eq]
  let Q := fun i => (q i : ℝ)
  let ρ := state e c
  have hq' (i) : 0 < Q i := by unfold Q; exact_mod_cast hq i
  have hδ : 0 < (δ : ℝ) := by exact_mod_cast hd'
  have he (k : ι × ι) : directedPass q (singleRate k) (δ * z k + δ) c = false ↔
      dissipation e ρ Q (realRates (singleRate k)) < ((δ : ℝ) * z k + δ) * relative e ρ Q := by
    rw [← Bool.not_eq_true,directed_iff e _ _ _ _ hq,not_le,
      Rat.cast_add,Rat.cast_mul,Rat.cast_natCast]
    rfl
  have hu (x : Trial e Q) (k) : cost x k =
      dissipation e x.val Q (realRates (singleRate k)) / relative e x.val Q := by
    unfold cost
    congr 2
    funext i j
    simp [realRates,singleRate,apply_ite Rat.cast]
  constructor
  · intro h
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    have hi := (he (i,i)).mp (h _)
    have hp : 0 ≤ dissipation e ρ Q (realRates (singleRate (i,i))) := by
      have hr (a b) : 0 ≤ realRates (singleRate (i,i)) a b := by
        unfold realRates singleRate
        split <;> norm_num
      exact production_nonneg (fun _ _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (hq' _).le (hr _ _)) (weights_nonneg e ρ _ _))
          (weights_nonneg e ρ _ _))
        (fun a _ hlt => log_lt_log (show 0 < ratio ρ Q a from
          div_pos (state_pos e c _) (hq' _)) hlt)
    have hd : 0 < relative e ρ Q := by
      by_contra! hh
      exact (hp.trans_lt hi).not_ge (mul_nonpos_of_nonneg_of_nonpos
        (by positivity) hh)
    refine ⟨⟨ρ,state_pos e c,hd⟩,rfl,fun k => ?_⟩
    exact (hu ⟨ρ,state_pos e c,hd⟩ k).trans_lt ((div_lt_iff₀ hd).mpr ((he k).mp (h k)))
  rintro ⟨x,hx,h⟩ k
  have hl := h k
  rw [hu] at hl
  have hh := (div_lt_iff₀ x.property.2).mp hl
  rw [hx] at hh
  exact (he k).mpr hh

end QuantumRelaxation.Grid
