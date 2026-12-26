/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringMedian
import Mathlib.Tactic.Module

/-!
# Balancing the opposite pairs

A minimizing center lets one member of an opposite pair be removed.

## i. Overview

Give each pair the same signed excess in probability. At a geometric median the
resulting vector contributions cancel. Increase the excess to the lightest radius,
so that a block vanishes. If the median coincides with a vertex this happens at zero
excess. Put the remaining scalar budget in a different pair.

## ii. Key results

- `Steering.balanced_center` translates the four signed sums.
- `Steering.balanced_pairs` constructs positive blocks with a missing outcome.

## iii. Table of contents

- A. Finding the center
- B. Scalar excess
- C. Constructing the pairs

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

variable {A B C : HermitianMat Qubit ℂ}

/-! ## A. Finding the center -/

/-- The four signed sums with even parity. -/
def vertices (A B C : HermitianMat Qubit ℂ) : Fin 4 → HermitianMat Qubit ℂ :=
  ![A + B + C, A - B - C, -A + B - C, -A - B + C]

lemma fit_cost (h : FitsCenter A B C) :
    ∃ W : HermitianMat Qubit ℂ, ∑ i, radial (W + vertices A B C i) ≤ 4 := by
  obtain ⟨W, r, s, t, u, he, hr, hs, ht, hu⟩ := h
  refine ⟨W, ?_⟩
  rw [Fin.sum_univ_four]
  change radial (W + (A + B + C)) + radial (W + (A - B - C)) +
    radial (W + (-A + B - C)) + radial (W + (-A - B + C)) ≤ 4
  simp only [sub_eq_add_neg, ← add_assoc]
  simp only [sub_eq_add_neg] at hr hs ht hu
  exact (add_le_add (add_le_add (add_le_add (radial_le hr) (radial_le hs))
    (radial_le ht)) (radial_le hu)).trans_eq he

lemma center_trace (V : Fin 4 → HermitianMat Qubit ℂ) (r : ℝ) (hr : ∀ i, (V i).trace = r)
    (hb : (∀ i, 0 < ‖V i‖) → ∑ i, ‖V i‖⁻¹ • V i = 0) : r = 0 := by
  by_contra hn
  have hp (i : Fin 4) : 0 < ‖V i‖ := by
    apply norm_pos_iff.mpr
    intro h
    exact hn ((hr i).symm.trans (by rw [h, HermitianMat.trace_zero]))
  have ht := congrArg HermitianMat.trace (hb hp)
  simp only [HermitianMat.trace_sum, HermitianMat.trace_smul, hr, ← Finset.sum_mul,
    HermitianMat.trace_zero] at ht
  have hs : 0 < ∑ i, ‖V i‖⁻¹ :=
    Finset.sum_pos (fun i _ => inv_pos.mpr (hp i)) Finset.univ_nonempty
  exact mul_ne_zero hs.ne' hn ht

lemma balanced_center (ha : A.trace = 0) (hb : B.trace = 0) (hc : C.trace = 0)
    (h : FitsCenter A B C) :
    ∃ W : HermitianMat Qubit ℂ, let V := fun i => W + vertices A B C i;
      (∀ i, (V i).trace = 0) ∧ (∑ i, radial (V i)) ≤ 4 ∧
        ((∀ i, 0 < ‖V i‖) → ∑ i, ‖V i‖⁻¹ • V i = 0) := by
  obtain ⟨U, hu⟩ := fit_cost h
  obtain ⟨W, hw⟩ := median_exists (vertices A B C)
  let V := fun i => W + vertices A B C i
  have he (i : Fin 4) : (V i).trace = W.trace := by
    fin_cases i <;> simp [V, vertices, HermitianMat.trace_add, HermitianMat.trace_sub,
      HermitianMat.trace_neg, ha, hb, hc]
  have hd (hp : ∀ i, 0 < ‖V i‖) : ∑ i, ‖V i‖⁻¹ • V i = 0 := by
    apply median_balance V hp
    intro y
    refine (hw (W - y)).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [sub_add_eq_add_sub]
  refine ⟨W, fun i => (he i).trans (center_trace V _ he hd), ?_, hd⟩
  simp only [radial, ← Finset.sum_div] at hu ⊢
  exact (div_le_div_of_nonneg_right (hw U) (Real.sqrt_nonneg _)).trans hu

/-! ## B. Scalar excess -/

/-- Relative changes in pair weights, chosen to give a common absolute excess. -/
lemma excess_weights (V : Fin 4 → HermitianMat Qubit ℂ)
    (hb : (∀ i, 0 < ‖V i‖) → ∑ i, ‖V i‖⁻¹ • V i = 0) :
    ∃ (q : Fin 4 → ℝ) (d : ℝ) (j : Fin 4),
      (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧ (∀ i, q i * radial (V i) = d) ∧
      (∑ i, q i • V i) = 0 ∧ (q j = 1 ∨ V j = 0) := by
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ
    (fun i => ‖V i‖) Finset.univ_nonempty
  rcases (norm_nonneg (V j)).eq_or_lt with hz | hp
  · refine ⟨fun _ => 0, 0, j, by simp, by simp, by simp, Or.inr (norm_eq_zero.mp hz.symm)⟩
  have hn (i : Fin 4) : 0 < ‖V i‖ := hp.trans_le (hj i (Finset.mem_univ i))
  refine ⟨fun i => ‖V j‖ * ‖V i‖⁻¹, radial (V j), j, ?_, ?_, ?_, Or.inl (mul_inv_cancel₀ hp.ne')⟩
  · intro i
    dsimp only
    rw [← div_eq_mul_inv]
    exact ⟨div_nonneg hp.le (hn i).le, (div_le_one (hn i)).mpr (hj i (Finset.mem_univ i))⟩
  · intro i
    rw [radial, radial, ← mul_div_assoc, mul_assoc, inv_mul_cancel₀ (hn i).ne', mul_one]
  · simp only [mul_smul, ← Finset.smul_sum, hb hn, smul_zero]

lemma spend_slack (r : Fin 4 → ℝ) (hr : ∑ i, r i ≤ 4) (j : Fin 4) :
    ∃ l : Fin 4 → ℝ, (∀ i, 0 ≤ l i) ∧ l j = 0 ∧ ∑ i, (r i + l i) = 4 := by
  obtain ⟨k, hk⟩ := exists_ne j
  refine ⟨fun i => if i = k then 4 - ∑ i, r i else 0, ?_, by simp [hk.symm], ?_⟩
  · intro i
    dsimp only
    split
    · exact sub_nonneg.mpr hr
    · exact le_rfl
  · rw [Finset.sum_add_distrib]
    simp

/-! ## C. Constructing the pairs -/

/-- Increase the positive vertex by the indicated fraction and add unused scalar mass. -/
def pairCell (X : HermitianMat Qubit ℂ) (r q l : ℝ) : HermitianMat Qubit ℂ :=
  (1 / 16 : ℝ) • ((1 + q) • (r • (1 : HermitianMat Qubit ℂ) + X) +
    l • (1 : HermitianMat Qubit ℂ))

lemma cell_positive {X : HermitianMat Qubit ℂ} {r q l : ℝ} (h : HasLength X r)
    (hq : 0 ≤ 1 + q) (hl : 0 ≤ l) : 0 ≤ pairCell X r q l :=
  smul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16)
    (add_nonneg (smul_nonneg hq h.shift) (smul_nonneg hl zero_le_one))

lemma cell_sum (X : HermitianMat Qubit ℂ) (r q l : ℝ) :
    pairCell X r q l + pairCell (-X) r (-q) l =
      (1 / 8 : ℝ) • ((r + l) • (1 : HermitianMat Qubit ℂ) + q • X) := by
  unfold pairCell
  module

lemma cell_diff (X : HermitianMat Qubit ℂ) (r q l : ℝ) :
    pairCell X r q l - pairCell (-X) r (-q) l =
      (1 / 8 : ℝ) • ((q * r) • (1 : HermitianMat Qubit ℂ) + X) := by
  unfold pairCell
  module

lemma balanced_pairs (ha : A.trace = 0) (hb : B.trace = 0) (hc : C.trace = 0)
    (h : FitsCenter A B C) :
    ∃ (G H : Fin 4 → HermitianMat Qubit ℂ) (D : HermitianMat Qubit ℂ) (j : Fin 4),
      (∀ i, 0 ≤ G i) ∧ (∀ i, 0 ≤ H i) ∧ H j = 0 ∧
      (∑ i, (G i + H i)) = (1 / 2 : ℝ) • (1 : HermitianMat Qubit ℂ) ∧
      ∀ i, G i - H i = (1 / 8 : ℝ) • (D + vertices A B C i) := by
  obtain ⟨W, ht, hr, he⟩ := balanced_center ha hb hc h
  let V := fun i => W + vertices A B C i
  obtain ⟨q, d, j, hq, hd, hv, hj⟩ := excess_weights V he
  obtain ⟨l, hl, hz, hs⟩ := spend_slack (fun i => radial (V i)) hr j
  refine ⟨fun i => pairCell (V i) (radial (V i)) (q i) (l i),
    fun i => pairCell (-(V i)) (radial (V i)) (-(q i)) (l i),
    d • (1 : HermitianMat Qubit ℂ) + W, j, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i => cell_positive (radial_length (ht i)) (by linarith [(hq i).1]) (hl i)
  · exact fun i => cell_positive (radial_length (ht i)).neg (by linarith [(hq i).2]) (hl i)
  · rcases hj with hj | hj
    · simp [pairCell, hj, hz]
    · simp [pairCell, hj, hz, radial]
  · simp only [cell_sum, ← Finset.smul_sum]
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, hv,
      add_zero]
    rw [hs]
    module
  · intro i
    rw [cell_diff, hd, add_assoc]

end Steering
