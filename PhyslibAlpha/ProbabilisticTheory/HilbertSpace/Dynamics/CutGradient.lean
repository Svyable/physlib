/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.EntropyCut

/-!
# Supporting planes for reversible entropy production
The directed relative entropy on edges gives a local formula for the gradient.

## i. Overview
The two coefficients of an edge tangent combine by detailed balance.
On a two-level profile the combined coefficient is proportional to the exit rate.

## ii. Key results
* `edge_support` gives a global affine minorant.
* `force_split` identifies the gradient on a partition.

## iii. Table of contents
* A. Directed entropy
* B. Cut gradients

## iv. References
Uses the results in EntropyCut.
-/

@[expose] public section
noncomputable section
open Finset Real Filter Topology ReversibleFlow
namespace QuantumRelaxation.Cut

variable {ι : Type*} [Fintype ι] {q x z : ι → ℝ} {r : ι → ι → ℝ}
  {m g a : ℝ} {s : ι → Bool}

/-! ## A. Directed entropy -/

/-- Relative entropy for a single pair of positive, unnormalized masses. -/
def edgeKL (x y : ℝ) := x*(log x-log y)-x+y

/-- First and transposed second partial derivatives combined by reversibility. -/
def response (x y : ℝ) := log x-log y + (1-y/x)

/-- Production in likelihood ratio coordinates. -/
def directed (q : ι → ℝ) (r : ι → ι → ℝ) (x : ι → ℝ) :=
  ∑ i, ∑ j, q i * r i j * edgeKL (x i) (x j)

/-- Derivative per unit of population transferred to site i. -/
def force (r : ι → ι → ℝ) (z : ι → ℝ) (i : ι) :=
  ∑ j, r i j * response (z i) (z j)

lemma edge_nonnegative {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 ≤ edgeKL u v := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hv hu)) hu.le
  rw [log_div hv.ne' hu.ne',mul_sub,mul_sub,mul_div_cancel₀ _ hu.ne'] at h
  unfold edgeKL
  linarith

lemma edge_support {u v b c : ℝ} (hu : 0 < u) (hv : 0 < v) (hb : 0 < b) (hc : 0 < c) :
    (log b-log c)*u + (1-b/c)*v ≤ edgeKL u v := by
  have h := edge_nonnegative hu (mul_pos (div_pos hb hc) hv)
  rw [edgeKL,log_mul (div_pos hb hc).ne' hv.ne',log_div hb.ne' hc.ne'] at h
  unfold edgeKL
  linarith only [h]

lemma swap_sum (h : Network q r m g) (f : ι → ι → ℝ) :
    (∑ i, ∑ j, q i*r i j*f j i) = ∑ i, ∑ j, q i*r i j*f i j := by
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h.balance j i]

lemma directed_eq (h : Network q r m g) (x : ι → ℝ) :
    directed q r x = classicalI q r (fun i => q i*x i) := by
  rw [population_form h.balance h.positive,production,eq_div_iff (by norm_num : (2:ℝ) ≠ 0)]
  have he := swap_sum h (fun i j => edgeKL (x i) (x j))
  unfold directed
  rw [mul_two]
  nth_rw 1 [← he]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by unfold edgeKL; ring

/-- Evaluate the supporting plane at an arbitrary vector, including signed directions. -/
lemma plane_sum (h : Network q r m g) (z v : ι → ℝ) :
    (∑ i, ∑ j, q i*r i j*((log (z i)-log (z j))*v i + (1-z i/z j)*v j)) =
      ∑ i, q i*v i*force r z i := by
  simp only [mul_add,sum_add_distrib]
  rw [swap_sum h (fun i j => (1-z j/z i)*v i),← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib,force,mul_sum]
  exact sum_congr rfl fun j _ => by unfold response; ring

lemma force_value (h : Network q r m g) (hz : ∀ i, 0 < z i) :
    ∑ i, q i*z i*force r z i = directed q r z := by
  rw [← plane_sum h,directed]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have he : z i/z j*z j = z i := div_mul_cancel₀ _ (hz j).ne'
  unfold edgeKL
  rw [sub_mul (1:ℝ),one_mul,he]
  ring

/-! ## B. Cut gradients -/

/-- Rate of leaving the current side of the partition. -/
def exitToOther (r : ι → ι → ℝ) (s : ι → Bool) (i : ι) :=
  ∑ j, if s i = s j then 0 else r i j

/-- Strong lumpability for the two-state projection. -/
def Lumpable (r : ι → ι → ℝ) (s : ι → Bool) :=
  ∀ i j, s i = s j → exitToOther r s i = exitToOther r s j

lemma force_split (r : ι → ι → ℝ) (s : ι → Bool) (f : Bool → ℝ) (hf : ∀ b, 0 < f b) (i : ι) :
    force r (fun j => f (s j)) i = exitToOther r s i * response (f (s i)) (f (!s i)) := by
  rw [force,exitToOther,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  cases ha : s i <;> cases hb : s j <;> simp [response,(hf _).ne']

end QuantumRelaxation.Cut
