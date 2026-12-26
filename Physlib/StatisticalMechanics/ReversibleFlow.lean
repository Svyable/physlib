/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.Linarith

/-!

# Reversible flow on a finite network

Heat conduction and detailed balance share a symmetric conductance law.

## i. Overview

At vertex `i` the stored quantity is `q i * u i`. For heat, `q` is heat capacity and
`u` is temperature. For a reversible master equation with equilibrium weights `q`,
`u` is the density ratio `p / q` and `c i j` is the equilibrium flux from `i` to `j`.
Detailed balance makes this flux symmetric. With normalized probabilities the functional
`∑ i, q i * (u i * log (u i))` is relative entropy. Its derivative requires positive
ratios only at the time under consideration. No connectedness assumption is needed.

## ii. Key results

- `ReversibleFlow.hasDerivAt_mass` gives conservation of the weighted total.
- `ReversibleFlow.hasDerivAt_energy` and `ReversibleFlow.hasDerivAt_entropy` give exact rates.
- `ReversibleFlow.production_eq_zero_iff` detects equilibrium on each conducting edge.

## iii. Table of contents

- A. Conductance and dissipation
- B. Evolution

## iv. References

The identities follow directly from finite summation and the product rule.

-/

@[expose] public section

noncomputable section

open Real Finset

namespace ReversibleFlow

variable {ι : Type*} [Fintype ι] (c : ι → ι → ℝ)

/-! ## A. Conductance and dissipation -/

/-- Net inflow into a vertex. -/
def inflow (u : ι → ℝ) (i : ι) : ℝ := ∑ j, c i j * (u j - u i)

/-- Dissipation against a test potential, counting each unordered pair once. -/
def production (u v : ι → ℝ) : ℝ :=
  (∑ i, ∑ j, c i j * ((u i - u j) * (v i - v j))) / 2

/-- Discrete integration by parts for symmetric conductances. -/
lemma pairing (hs : ∀ i j, c i j = c j i) (u v : ι → ℝ) :
    ∑ i, inflow c u i * v i = -production c u v := by
  unfold inflow production
  simp only [sum_mul]
  let a := fun i j => c i j * (u j - u i) * v i
  have h : (∑ i, ∑ j, c i j * ((u i - u j) * (v i - v j))) =
      ∑ i, ∑ j, -(a i j + a j i) := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold a
    rw [hs j i]
    ring
  simp only [sum_neg_distrib, sum_add_distrib] at h
  rw [sum_comm (f := fun i j => a j i)] at h
  change (∑ i, ∑ j, a i j) = _
  rw [h]
  ring

variable {c} {u v : ι → ℝ}

omit [Fintype ι] in
private lemma edge_pos (hm : ∀ i j, u i < u j → v i < v j)
    {i j : ι} (hne : u i ≠ u j) : 0 < (u i - u j) * (v i - v j) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (hm i j h))
  · exact mul_pos (sub_pos.mpr h) (sub_pos.mpr (hm j i h))

omit [Fintype ι] in
private lemma edge_nonneg (hc : ∀ i j, 0 ≤ c i j)
    (hm : ∀ i j, u i < u j → v i < v j) (i j : ι) :
    0 ≤ c i j * ((u i - u j) * (v i - v j)) := by
  by_cases h : u i = u j
  · simp [h]
  exact mul_nonneg (hc i j) (edge_pos hm h).le

lemma production_nonneg (hc : ∀ i j, 0 ≤ c i j)
    (hm : ∀ i j, u i < u j → v i < v j) : 0 ≤ production c u v :=
  div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ => edge_nonneg hc hm i j)
    (by norm_num)

/-- Strict ordering on the observed values suffices, even on a disconnected network. -/
lemma production_eq_zero_iff (hc : ∀ i j, 0 ≤ c i j)
    (hm : ∀ i j, u i < u j → v i < v j) :
    production c u v = 0 ↔ ∀ i j, 0 < c i j → u i = u j := by
  unfold production
  rw [div_eq_zero_iff, or_iff_left (by norm_num : (2 : ℝ) ≠ 0)]
  constructor
  · intro h i j hij
    have hi := (sum_eq_zero_iff_of_nonneg (fun k _ =>
      sum_nonneg fun l _ => edge_nonneg hc hm k l)).mp h i (mem_univ i)
    have hj := (sum_eq_zero_iff_of_nonneg (fun l _ =>
      edge_nonneg hc hm i l)).mp hi j (mem_univ j)
    exact Classical.byContradiction fun hn => (mul_pos hij (edge_pos hm hn)).ne' hj
  · intro h
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    rcases (hc i j).eq_or_lt with he | he
    · rw [← he, zero_mul]
    · simp [h i j he]

/-! ## B. Evolution -/

variable {q d : ι → ℝ} {x : ℝ → ι → ℝ} {t : ℝ}

/-- Instantaneous evolution with velocity `d` and storage weights `q`. -/
def Evolves (c : ι → ι → ℝ) (q : ι → ℝ) (x : ℝ → ι → ℝ) (t : ℝ) (d : ι → ℝ) : Prop :=
  ∀ i, HasDerivAt (fun s => x s i) (d i) t ∧ q i * d i = inflow c (x t) i

/-- A single chain rule for extensive observables of the network. -/
lemma hasDerivAt_observable (hs : ∀ i j, c i j = c j i) (hx : Evolves c q x t d)
    {φ : ℝ → ℝ} (hφ : ∀ i, HasDerivAt φ (v i) (x t i)) :
    HasDerivAt (fun s => ∑ i, q i * φ (x s i)) (-production c (x t) v) t := by
  rw [← pairing c hs]
  refine HasDerivAt.fun_sum fun i _ => ?_
  rw [← (hx i).2, mul_right_comm, mul_assoc]
  exact ((hφ i).comp t (hx i).1).const_mul (q i)

/-- Conservation of total mass or heat. -/
lemma hasDerivAt_mass (hs : ∀ i j, c i j = c j i) (hx : Evolves c q x t d) :
    HasDerivAt (fun s => ∑ i, q i * x s i) 0 t := by
  simpa [production] using hasDerivAt_observable hs hx
    (φ := fun z => z) (v := fun _ => 1) (fun i => hasDerivAt_id' (x t i))

/-- Exact decay rate of the weighted half square norm. -/
lemma hasDerivAt_energy (hs : ∀ i j, c i j = c j i) (hx : Evolves c q x t d) :
    HasDerivAt (fun s => ∑ i, q i * (x s i ^ 2 / 2))
      (-production c (x t) (x t)) t := by
  apply hasDerivAt_observable hs hx (φ := fun z => z ^ 2 / 2)
  intro i
  convert ((hasDerivAt_id' (x t i)).pow 2).div_const (2 : ℝ) using 1
  ring

/-- Relative entropy loses exactly the logarithmic edge production per unit time. -/
lemma hasDerivAt_entropy (hs : ∀ i j, c i j = c j i) (hx : Evolves c q x t d)
    (hp : ∀ i, 0 < x t i) :
    HasDerivAt (fun s => ∑ i, q i * (x s i * log (x s i)))
      (-production c (x t) (fun i => log (x t i))) t := by
  have h : production c (x t) (fun i => log (x t i) + 1) =
      production c (x t) (fun i => log (x t i)) := by
    simp [production]
  rw [← h]
  apply hasDerivAt_observable hs hx (φ := fun z => z * log z)
  intro i
  have hd := hasDerivAt_id' (x t i)
  convert hd.mul (hd.log (hp i).ne') using 1
  simp [(hp i).ne']

/-- At positive ratios, vanishing entropy loss is equivalent to local balance. -/
lemma entropy_stationary_iff (hs : ∀ i j, c i j = c j i) (hc : ∀ i j, 0 ≤ c i j)
    (hx : Evolves c q x t d) (hp : ∀ i, 0 < x t i) :
    deriv (fun s => ∑ i, q i * (x s i * log (x s i))) t = 0 ↔
      ∀ i j, 0 < c i j → x t i = x t j := by
  rw [(hasDerivAt_entropy hs hx hp).deriv, neg_eq_zero]
  exact production_eq_zero_iff hc fun i _ h => log_lt_log (hp i) h

/-- A single unbalanced conducting edge forces strict relative entropy decay. -/
lemma entropy_strict (hs : ∀ i j, c i j = c j i) (hc : ∀ i j, 0 ≤ c i j)
    (hx : Evolves c q x t d) (hp : ∀ i, 0 < x t i)
    {i j : ι} (hij : 0 < c i j) (hne : x t i ≠ x t j) :
    deriv (fun s => ∑ k, q k * (x s k * log (x s k))) t < 0 := by
  refine lt_of_le_of_ne ?_ fun h => hne ((entropy_stationary_iff hs hc hx hp).mp h i j hij)
  rw [(hasDerivAt_entropy hs hx hp).deriv, neg_nonpos]
  exact production_nonneg hc fun k _ h => log_lt_log (hp k) h

/-- The heat capacity weighted mean has zero derivative. -/
lemma hasDerivAt_mean (hs : ∀ i j, c i j = c j i) (hx : Evolves c q x t d) :
    HasDerivAt (fun s => (∑ i, q i * x s i) / ∑ i, q i) 0 t := by
  simpa using (hasDerivAt_mass hs hx).div_const (∑ i, q i)

/-- No loss of quadratic energy precisely when every conducting edge is isothermal. -/
lemma energy_stationary_iff (hs : ∀ i j, c i j = c j i) (hc : ∀ i j, 0 ≤ c i j)
    (hx : Evolves c q x t d) :
    deriv (fun s => ∑ i, q i * (x s i ^ 2 / 2)) t = 0 ↔
      ∀ i j, 0 < c i j → x t i = x t j := by
  rw [(hasDerivAt_energy hs hx).deriv, neg_eq_zero]
  exact production_eq_zero_iff hc fun _ _ h => h

end ReversibleFlow
