/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.Thermodynamics.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.Ring

/-!
# Heat conduction on a finite network

## i. Overview

Consider bodies with constant positive heat capacities and symmetric nonnegative thermal
conductances. The bodies are insulated from the environment. All quantities here are real
coordinates in a fixed consistent system of units, as in the ideal gas model.

The heat balance conserves total heat and dissipates the capacity-weighted squared temperature
deviation from any constant reference. The deviation is a Lyapunov functional, not physical
thermal energy. Dissipation vanishes precisely when temperature is constant across every edge
with positive conductance.

## ii. Key results

- `HeatNetwork.hasDerivAt_heat`: total heat conservation.
- `HeatNetwork.hasDerivAt_deviation`: the exact derivative of the quadratic deviation.
- `HeatNetwork.dissipation_eq_zero_iff`: equality on conducting edges.
- `HeatNetwork.eq_of_dissipation_eq_zero`: equality along conducting paths.

## iii. Table of contents

- A. Finite network model
- B. Conservation and dissipation identities
- C. Trajectories and derivative laws
- D. Zero dissipation

## iv. References

See `Physlib.Thermodynamics.Temperature.Basic` for the temperature-coordinate convention.
The finite heat balance and its assumptions are stated explicitly in this module.
-/

@[expose] public section

open scoped BigOperators

namespace Thermodynamics

/-! ## A. Finite network model -/

/-- Heat capacities and conductances for an insulated finite network of bodies. -/
structure HeatNetwork (ι : Type*) where
  /-- Heat capacity of a body. -/
  capacity : ι → ℝ
  /-- Thermal conductance between two bodies. -/
  conductance : ι → ι → ℝ
  capacity_pos : ∀ i, 0 < capacity i
  conductance_nonneg : ∀ i j, 0 ≤ conductance i j
  conductance_symm : ∀ i j, conductance i j = conductance j i

namespace HeatNetwork

variable {ι : Type*} [Fintype ι] (N : HeatNetwork ι)

noncomputable section

/-- Net inflow of heat to body `i` at temperatures `T`. -/
def inflow (T : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, N.conductance i j * (T j - T i)

/-- Total heat (with a fixed additive energy reference). -/
def heat (T : ι → ℝ) : ℝ := ∑ i, N.capacity i * T i

/-- Half the capacity-weighted squared deviation from reference temperature `r`. -/
def deviation (r : ℝ) (T : ι → ℝ) : ℝ := ∑ i, (N.capacity i / 2) * (T i - r) ^ 2

/-- The nonnegative dissipation, counting each unordered pair once. -/
def dissipation (T : ι → ℝ) : ℝ :=
  (1 / 2) * ∑ i, ∑ j, N.conductance i j * (T i - T j) ^ 2

/-! ## B. Conservation and dissipation identities -/

/-- Symmetric conduction has zero total heat inflow. -/
lemma sum_inflow_eq_zero (T : ι → ℝ) : ∑ i, N.inflow T i = 0 := by
  unfold inflow
  have h : (∑ i, ∑ j, N.conductance i j * (T j - T i)) =
      -(∑ i, ∑ j, N.conductance i j * (T j - T i)) := by
    calc
      _ = ∑ i, ∑ j, N.conductance j i * (T i - T j) := Finset.sum_comm
      _ = _ := by
        simp only [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [N.conductance_symm j i]
        ring
  linarith

/-- Symmetrizing the weighted inflows gives the exact dissipation. -/
lemma sum_deviation_mul_inflow (r : ℝ) (T : ι → ℝ) :
    ∑ i, (T i - r) * N.inflow T i = -N.dissipation T := by
  let f (i j : ι) := (T i - r) * (N.conductance i j * (T j - T i))
  have h₁ : (∑ i, (T i - r) * N.inflow T i) = ∑ i, ∑ j, f i j := by
    simp only [inflow, Finset.mul_sum, f]
  have h₂ : (∑ i, ∑ j, f i j) = ∑ i, ∑ j, f j i := Finset.sum_comm
  have h₃ : (∑ i, ∑ j, f i j) + (∑ i, ∑ j, f j i) =
      -(∑ i, ∑ j, N.conductance i j * (T i - T j) ^ 2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [f]
    rw [N.conductance_symm j i]
    ring
  rw [h₁, dissipation]
  linarith

/-! ## C. Trajectories and derivative laws -/

/-- The temperature trajectory satisfies the insulated network heat balance at time `t`. -/
def IsHeatBalanceAt (T : ℝ → ι → ℝ) (v : ι → ℝ) (t : ℝ) : Prop :=
  (∀ i, HasDerivAt (fun s ↦ T s i) (v i) t) ∧
    ∀ i, N.capacity i * v i = N.inflow (T t) i

/-- The heat balance conserves total heat. -/
lemma hasDerivAt_heat {T : ℝ → ι → ℝ} {v : ι → ℝ} {t : ℝ}
    (h : N.IsHeatBalanceAt T v t) :
    HasDerivAt (fun s ↦ N.heat (T s)) 0 t := by
  have hd := HasDerivAt.sum (fun i (_ : i ∈ Finset.univ) ↦ (h.1 i).const_mul (N.capacity i))
  simp only [h.2, N.sum_inflow_eq_zero] at hd
  convert hd using 1
  funext s
  simp only [heat, Finset.sum_apply]

/-- Exact decay rate of the capacity-weighted squared temperature deviation. -/
lemma hasDerivAt_deviation (r : ℝ) {T : ℝ → ι → ℝ} {v : ι → ℝ} {t : ℝ}
    (h : N.IsHeatBalanceAt T v t) :
    HasDerivAt (fun s ↦ N.deviation r (T s)) (-N.dissipation (T t)) t := by
  have hd (i : ι) : HasDerivAt (fun s ↦ (N.capacity i / 2) * (T s i - r) ^ 2)
      ((T t i - r) * N.inflow (T t) i) t := by
    convert (((h.1 i).sub_const r).pow 2).const_mul (N.capacity i / 2) using 1
    norm_num
    rw [← h.2 i]
    ring
  have hs := HasDerivAt.sum (fun i (_ : i ∈ Finset.univ) ↦ hd i)
  rw [N.sum_deviation_mul_inflow] at hs
  convert hs using 1
  funext s
  simp only [deviation, Finset.sum_apply]

/-! ## D. Zero dissipation -/

/-- Dissipation is nonnegative. -/
lemma dissipation_nonneg (T : ι → ℝ) : 0 ≤ N.dissipation T := by
  unfold dissipation
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (N.conductance_nonneg i j) (sq_nonneg _))

/-- Dissipation vanishes exactly when each conducting pair is at the same temperature. -/
lemma dissipation_eq_zero_iff (T : ι → ℝ) :
    N.dissipation T = 0 ↔ ∀ i j, 0 < N.conductance i j → T i = T j := by
  have hn (i j : ι) : 0 ≤ N.conductance i j * (T i - T j) ^ 2 :=
    mul_nonneg (N.conductance_nonneg i j) (sq_nonneg _)
  unfold dissipation
  constructor
  · intro h i j hij
    have hsum : (∑ i, ∑ j, N.conductance i j * (T i - T j) ^ 2) = 0 := by linarith
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hn i j)).mp hsum i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ hn i j)).mp hi j (Finset.mem_univ j)
    have hz := (mul_eq_zero.mp hj).resolve_left hij.ne'
    rw [pow_two] at hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).elim id id)
  · intro h
    have hzero (i j : ι) : N.conductance i j * (T i - T j) ^ 2 = 0 := by
      by_cases hij : 0 < N.conductance i j
      · simp [h i j hij]
      · have hz : N.conductance i j = 0 := le_antisymm (le_of_not_gt hij)
          (N.conductance_nonneg i j)
        simp [hz]
    simp [hzero]

/-- Along a connected support, zero dissipation forces a common temperature. -/
lemma eq_of_dissipation_eq_zero {T : ι → ℝ} (h : N.dissipation T = 0)
    {i j : ι} (hpath : Relation.ReflTransGen (fun i j ↦ 0 < N.conductance i j) i j) :
    T i = T j := by
  induction hpath with
  | refl => rfl
  | tail _ hlast ih => exact ih.trans ((N.dissipation_eq_zero_iff T).mp h _ _ hlast)

end

end HeatNetwork

end Thermodynamics
