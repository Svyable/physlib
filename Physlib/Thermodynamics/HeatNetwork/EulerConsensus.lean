/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.Thermodynamics.HeatNetwork.Connectivity
public import Physlib.ClassicalMechanics.Consensus
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Explicit Euler averaging on heat networks

## i. Overview

The explicit Euler update of the native insulated heat balance is a row-stochastic
matrix action whenever the time increment is nonnegative and its product with every
outgoing thermal rate is at most one. It conserves the capacity-weighted total heat.

Under that condition, the observable contraction theorem gives an exact one-step
temperature disagreement coefficient, with an attaining binary temperature profile.
This is an algebraic property of the discrete update, not an approximation theorem
for the continuous heat equation.

The zero-conductance case is the identity for any increment. A connected four-body
path with strict positive diagonal nevertheless has coefficient one, so connectivity
alone does not guarantee strict contraction in a single step.

## ii. Key results

- `eulerKernel_mem_rowStochastic`: sufficient positivity condition.
- `eulerKernel_mulVec`: exact native heat-balance update.
- `heat_eulerKernel`: discrete conservation.
- `oscillation_euler_le`, `exists_euler_attains`: sharp disagreement estimate.
- `EulerExamples.path_four_coefficient`: connected strict-diagonal boundary.

## iii. Table of contents

- A. Euler kernel and row weights
- B. Heat conservation and sharp disagreement
- C. Connected path control

## iv. References

The native finite conductive heat-balance model is in
`Physlib.Thermodynamics.HeatNetwork`. The observable contraction estimate is in
`Physlib.ClassicalMechanics.Consensus`.
-/

@[expose] public section

open scoped Matrix BigOperators
open Finset
open ClassicalMechanics.Consensus

namespace Thermodynamics.HeatNetwork

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (N : HeatNetwork ι)

/-! ## A. Euler kernel and row weights -/

/-- The off-diagonal averaging rate of body i from body j, using capacity at i. -/
def eulerRate (i j : ι) : ℝ :=
  if j = i then 0 else N.conductance i j / N.capacity i

/-- Total outgoing rate, with self-conductance omitted. -/
def exitRate (i : ι) : ℝ := ∑ j, N.eulerRate i j

/-- The matrix of the explicit Euler heat update. -/
def eulerKernel (h : ℝ) : Matrix ι ι ℝ := fun i j =>
  (if j = i then 1 - h * N.exitRate i else 0) + h * N.eulerRate i j

/-- The sufficient time-step positivity condition. -/
def EulerCFL (h : ℝ) : Prop := 0 ≤ h ∧ ∀ i, h * N.exitRate i ≤ 1

lemma eulerRate_nonneg (i j : ι) : 0 ≤ N.eulerRate i j := by
  unfold eulerRate
  split
  · exact le_rfl
  · exact div_nonneg (N.conductance_nonneg i j) (N.capacity_pos i).le

lemma exitRate_nonneg (i : ι) : 0 ≤ N.exitRate i :=
  sum_nonneg (fun j _ => N.eulerRate_nonneg i j)

lemma eulerKernel_diag (h : ℝ) (i : ι) :
    N.eulerKernel h i i = 1 - h * N.exitRate i := by simp [eulerKernel, eulerRate]

lemma eulerKernel_offdiag (h : ℝ) {i j : ι} (hij : j ≠ i) :
    N.eulerKernel h i j = h * (N.conductance i j / N.capacity i) := by
  simp [eulerKernel, eulerRate, hij]

/-- The rows sum to one even when the step is not positivity preserving. -/
lemma eulerKernel_sum (h : ℝ) (i : ι) : ∑ j, N.eulerKernel h i j = 1 := by
  simp only [eulerKernel, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← mul_sum,
    exitRate]
  ring

lemma eulerKernel_mem_rowStochastic (h : ℝ) (hc : N.EulerCFL h) :
    N.eulerKernel h ∈ Matrix.rowStochastic ℝ ι := by
  apply Matrix.mem_rowStochastic_iff_sum.mpr
  refine ⟨?_, N.eulerKernel_sum h⟩
  intro i j
  unfold eulerKernel
  apply add_nonneg
  · split
    · exact sub_nonneg.mpr (hc.2 i)
    · exact le_rfl
  · exact mul_nonneg hc.1 (N.eulerRate_nonneg i j)

/-- Strict row bounds make the stay-at-node weight positive. -/
lemma eulerKernel_diag_pos (h : ℝ) (hc : ∀ i, h * N.exitRate i < 1) (i : ι) :
    0 < N.eulerKernel h i i := by
  rw [N.eulerKernel_diag]
  exact sub_pos.mpr (hc i)

/-- On a network with no off-diagonal conduction, every step is the identity.
There is no necessity for a nonnegative time increment in this degenerate case. -/
lemma eulerKernel_eq_one_of_isolated (h : ℝ)
    (hz : ∀ i j, j ≠ i → N.conductance i j = 0) : N.eulerKernel h = 1 := by
  have hr (i j : ι) : N.eulerRate i j = 0 := by
    by_cases he : j = i
    · simp [eulerRate, he]
    · simp [eulerRate, he, hz i j he]
  have hd (i : ι) : N.exitRate i = 0 := by simp [exitRate, hr]
  ext i j
  by_cases he : j = i
  · subst j
    simp [N.eulerKernel_diag, hd]
  · rw [N.eulerKernel_offdiag h he, hz i j he]
    simp [Matrix.one_apply, Ne.symm he]

/-! ## B. Heat conservation and sharp disagreement -/

private lemma rate_sum_sub (T : ι → ℝ) (i : ι) :
    ∑ j, N.eulerRate i j * (T j - T i) = N.inflow T i / N.capacity i := by
  rw [inflow, ← sum_div]
  apply sum_congr rfl
  intro j _
  by_cases he : j = i
  · subst j
    simp [eulerRate]
  · rw [eulerRate, ite_eq_right he]
    ring

/-- Right action of the native matrix is exactly the physical-coordinate Euler update. -/
lemma eulerKernel_mulVec (h : ℝ) (T : ι → ℝ) (i : ι) :
    (N.eulerKernel h *ᵥ T) i = T i + h * (N.inflow T i / N.capacity i) := by
  calc
    _ = (1 - h * N.exitRate i) * T i + h * ∑ j, N.eulerRate i j * T j := by
      simp only [Matrix.mulVec, dotProduct, eulerKernel, add_mul, sum_add_distrib,
        ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, mul_assoc, ← mul_sum]
    _ = T i + h * ∑ j, N.eulerRate i j * (T j - T i) := by
      simp only [exitRate, mul_sub, sum_sub_distrib, ← sum_mul]
      ring
    _ = _ := by rw [N.rate_sum_sub]

/-- The discrete update conserves capacity-weighted heat, even without the positivity bound. -/
lemma heat_eulerKernel (h : ℝ) (T : ι → ℝ) :
    N.heat (N.eulerKernel h *ᵥ T) = N.heat T := by
  unfold heat
  simp only [N.eulerKernel_mulVec, mul_add, sum_add_distrib]
  have hs : (∑ i, N.capacity i * (h * (N.inflow T i / N.capacity i))) =
      h * ∑ i, N.inflow T i := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    field_simp [(N.capacity_pos i).ne'] <;> ring
  rw [hs, N.sum_inflow_eq_zero, mul_zero, add_zero]

variable [Nonempty ι]

/-- The actual Euler update has the exact observable disagreement upper bound. -/
lemma oscillation_euler_le (h : ℝ) (hc : N.EulerCFL h) (T : ι → ℝ) :
    oscillation (fun i => T i + h * (N.inflow T i / N.capacity i)) ≤
      coefficient (N.eulerKernel h) * oscillation T := by
  have he : (N.eulerKernel h *ᵥ T) =
      fun i => T i + h * (N.inflow T i / N.capacity i) := funext (N.eulerKernel_mulVec h T)
  rw [← he]
  exact oscillation_mulVec_le _ (N.eulerKernel_mem_rowStochastic h hc) T

/-- The coefficient is attained by the actual Euler update of a binary temperature profile. -/
lemma exists_euler_attains (h : ℝ) (hc : N.EulerCFL h) :
    ∃ T : ι → ℝ, (∀ i, T i = 0 ∨ T i = 1) ∧ oscillation T ≤ 1 ∧
      oscillation (fun i => T i + h * (N.inflow T i / N.capacity i)) =
        coefficient (N.eulerKernel h) := by
  obtain ⟨T, hb, ho, hT⟩ := exists_binary_attains _ (N.eulerKernel_mem_rowStochastic h hc)
  have he : (N.eulerKernel h *ᵥ T) =
      fun i => T i + h * (N.inflow T i / N.capacity i) := funext (N.eulerKernel_mulVec h T)
  exact ⟨T, hb, ho, he ▸ hT⟩

/-- Iterating an actual Euler update with variable admissible increments has the
product disagreement bound. No continuous-time approximation is asserted. -/
lemma euler_trajectory_bound (h : ℕ → ℝ) (hc : ∀ n, N.EulerCFL (h n))
    (T : ℕ → ι → ℝ) (ht : ∀ n i,
      T (n + 1) i = T n i + h n * (N.inflow (T n) i / N.capacity i)) :
    ∀ n, oscillation (T n) ≤
      (∏ k ∈ range n, coefficient (N.eulerKernel (h k))) * oscillation (T 0) := by
  apply trajectory_product_bound (fun n => N.eulerKernel (h n))
    (fun n => N.eulerKernel_mem_rowStochastic (h n) (hc n))
  intro n
  funext i
  rw [ht, N.eulerKernel_mulVec]

end

/-! ## C. Connected path control -/

namespace EulerExamples

noncomputable section

/-- Four unit heat capacities connected in a path with unit conductances. -/
def pathFour : HeatNetwork (Fin 4) where
  capacity := fun _ => 1
  conductance := fun i j => if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0
  capacity_pos := fun _ => zero_lt_one
  conductance_nonneg := fun _ _ => by split <;> norm_num
  conductance_symm := fun i j => by simp [or_comm]

lemma path_four_connected : pathFour.Connected := by
  let R : Fin 4 → Fin 4 → Prop := fun i j => 0 < pathFour.conductance i j
  have h01 : Relation.ReflTransGen R 0 1 := .single (by norm_num [R, pathFour])
  have h10 : Relation.ReflTransGen R 1 0 := .single (by norm_num [R, pathFour])
  have h12 : Relation.ReflTransGen R 1 2 := .single (by norm_num [R, pathFour])
  have h21 : Relation.ReflTransGen R 2 1 := .single (by norm_num [R, pathFour])
  have h23 : Relation.ReflTransGen R 2 3 := .single (by norm_num [R, pathFour])
  have h32 : Relation.ReflTransGen R 3 2 := .single (by norm_num [R, pathFour])
  intro i j
  change Relation.ReflTransGen R i j
  fin_cases i <;> fin_cases j
  all_goals first
    | exact .refl
    | exact h01
    | exact h10
    | exact h12
    | exact h21
    | exact h23
    | exact h32
    | exact h01.trans h12
    | exact h01.trans (h12.trans h23)
    | exact h12.trans h23
    | exact h21.trans h10
    | exact h32.trans h21
    | exact h32.trans (h21.trans h10)

lemma path_four_strict (i : Fin 4) : (1 / 4 : ℝ) * pathFour.exitRate i < 1 := by
  fin_cases i <;> norm_num [exitRate, eulerRate, pathFour, Fin.sum_univ_succ]

lemma path_four_cfl : pathFour.EulerCFL (1 / 4) :=
  ⟨by norm_num, fun i => (path_four_strict i).le⟩

/-- A connected path with strictly positive diagonal has no uniform single-step
strict oscillation reduction. Its endpoint rows have disjoint support. -/
lemma path_four_coefficient : coefficient (pathFour.eulerKernel (1 / 4)) = 1 := by
  apply le_antisymm (coefficient_le_one _ (pathFour.eulerKernel_mem_rowStochastic _ path_four_cfl))
  have hc := rowDistance_le_coefficient (pathFour.eulerKernel (1 / 4)) 0 3
  norm_num [rowDistance, eulerKernel, exitRate, eulerRate, pathFour, Fin.sum_univ_succ] at hc
  exact hc

lemma path_four_boundary : pathFour.Connected ∧
    (∀ i, 0 < pathFour.eulerKernel (1 / 4) i i) ∧
      coefficient (pathFour.eulerKernel (1 / 4)) = 1 :=
  ⟨path_four_connected, pathFour.eulerKernel_diag_pos _ path_four_strict, path_four_coefficient⟩

end

end EulerExamples

end Thermodynamics.HeatNetwork
