/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.ClassicalMechanics.Kuramoto.RootedFlow

/-!
# Directed shipment certificates for Kuramoto phase error

A supplied directed shipment yields an exact velocity-error certificate on rooted support.

## i. Overview

A directed capacitated shipment transports a part of the natural-frequency
excess to the deficit. Subtracting the two opposing shipments on each link
gives a bounded antisymmetric flow. Its total absolute velocity error is
exactly twice the unshipped supply. The rooted-support realization theorem
then lifts this error into actual sine phases.

A shipment satisfying a matching cut value certifies global optimality.
This module supplies the certificate adapter, not existence of a
maximum flow or a minimum cut. No external flow library is required.

## ii. Key results

- `shipmentFlow_bounded`: a net shipment is an antisymmetric bounded flow.
- `shipmentFlow_total_error`: total absolute error equals twice unshipped supply.
- `shipment_realizes_error`: realize the error using actual phases on rooted support.
- `shipment_cut_optimal_phase`: a supplied matching cut certifies optimality.
- `shipmentPair_exact`: explicit two-oscillator equality example.

## iii. Table of contents

- A. Shipments and bounded flows
- B. Realization and optimality
- C. Exact certificate client

## iv. References

The phase-realization model is that of
`Physlib.ClassicalMechanics.Kuramoto.RootedFlow`.
-/

@[expose] public section

namespace ClassicalMechanics.KuramotoNetwork

variable {ι : Type} [Fintype ι] [DecidableEq ι] (S : KuramotoNetwork ι)

/-!
## A. Shipments and bounded flows
-/

/-- Directed shipments with locally bounded supply and demand and exact
flow conservation. Opposing shipments may both be present. -/
structure Shipment (Ω : ℝ) (g : ι → ι → ℝ) (a c : ι → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ g i j
  capacity : ∀ i j, g i j ≤ S.coupling i j
  supply_nonneg : ∀ i, 0 ≤ a i
  supply_le : ∀ i, a i ≤ max 0 (S.frequency i - Ω)
  demand_nonneg : ∀ i, 0 ≤ c i
  demand_le : ∀ i, c i ≤ max 0 (Ω - S.frequency i)
  conservation : ∀ i, (∑ j, (g i j - g j i)) = a i - c i

/-- Net incoming shipment, in the convention of bounded flows. -/
noncomputable def shipmentFlow (g : ι → ι → ℝ) (i j : ι) : ℝ :=
  g j i - g i j

omit [DecidableEq ι] in
lemma shipmentFlow_bounded {Ω : ℝ} {g : ι → ι → ℝ} {a c : ι → ℝ}
    (h : S.Shipment Ω g a c) : S.IsBoundedFlow (shipmentFlow g) := by
  constructor
  · intro i j
    unfold shipmentFlow
    ring
  · intro i j
    rw [shipmentFlow, abs_le]
    have hij := h.capacity i j
    have hji := h.capacity j i
    rw [S.coupling_symm j i] at hji
    constructor
    · linarith [h.nonneg j i]
    · linarith [h.nonneg i j]

omit [DecidableEq ι] in
lemma shipment_balance {Ω : ℝ} {g : ι → ι → ℝ} {a c : ι → ℝ}
    (h : S.Shipment Ω g a c) : (∑ i, a i) = ∑ i, c i := by
  have he : (∑ i, ∑ j, (g i j - g j i)) = ∑ i, (a i - c i) :=
    Finset.sum_congr rfl fun i _ ↦ h.conservation i
  simp only [Finset.sum_sub_distrib] at he
  have hc : (∑ i, ∑ j, g i j) = ∑ i, ∑ j, g j i := Finset.sum_comm
  linarith

omit [DecidableEq ι] in
lemma shipmentFlow_error {Ω : ℝ} {g : ι → ι → ℝ} {a c : ι → ℝ}
    (h : S.Shipment Ω g a c) (i : ι) :
    |Ω - S.flowVelocity (shipmentFlow g) i| =
      |Ω - S.frequency i| - a i - c i := by
  have he : (∑ j, shipmentFlow g i j) = c i - a i := by
    simp only [shipmentFlow, Finset.sum_sub_distrib]
    have hi := h.conservation i
    rw [Finset.sum_sub_distrib] at hi
    linarith
  rw [flowVelocity, he]
  have ha := h.supply_le i
  have hc := h.demand_le i
  by_cases hp : Ω ≤ S.frequency i
  · rw [max_eq_left (by linarith : Ω - S.frequency i ≤ 0)] at hc
    have hcz : c i = 0 := le_antisymm hc (h.demand_nonneg i)
    rw [max_eq_right (by linarith : 0 ≤ S.frequency i - Ω)] at ha
    rw [hcz, abs_of_nonpos (by linarith : Ω - (S.frequency i + (0 - a i)) ≤ 0),
      abs_of_nonpos (by linarith : Ω - S.frequency i ≤ 0)]
    ring
  · rw [max_eq_left (by linarith : S.frequency i - Ω ≤ 0)] at ha
    have haz : a i = 0 := le_antisymm ha (h.supply_nonneg i)
    rw [max_eq_right (by linarith : 0 ≤ Ω - S.frequency i)] at hc
    rw [haz, abs_of_nonneg (by linarith : 0 ≤ Ω - (S.frequency i + (c i - 0))),
      abs_of_nonneg (by linarith : 0 ≤ Ω - S.frequency i)]
    ring

omit [DecidableEq ι] in
/-- The total excess equals half the total absolute mismatch at the mean
natural frequency. -/
lemma total_mismatch_eq_twice_supply (Ω : ℝ)
    (hΩ : (Fintype.card ι : ℝ) * Ω = ∑ i, S.frequency i) :
    (∑ i, |Ω - S.frequency i|) = 2 * ∑ i, max 0 (S.frequency i - Ω) := by
  have hz : (∑ i, (Ω - S.frequency i)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hΩ, sub_self]
  have he (i : ι) : |Ω - S.frequency i| =
      2 * max 0 (S.frequency i - Ω) + (Ω - S.frequency i) := by
    by_cases hi : Ω ≤ S.frequency i
    · rw [max_eq_right (by linarith : 0 ≤ S.frequency i - Ω),
        abs_of_nonpos (by linarith : Ω - S.frequency i ≤ 0)]
      ring
    · rw [max_eq_left (by linarith : S.frequency i - Ω ≤ 0),
        abs_of_nonneg (by linarith : 0 ≤ Ω - S.frequency i)]
      ring
  calc
    _ = ∑ i, (2 * max 0 (S.frequency i - Ω) + (Ω - S.frequency i)) :=
      Finset.sum_congr rfl fun i _ ↦ he i
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hz, add_zero]

omit [DecidableEq ι] in
lemma shipmentFlow_total_error {Ω : ℝ} {g : ι → ι → ℝ} {a c : ι → ℝ}
    (h : S.Shipment Ω g a c)
    (hΩ : (Fintype.card ι : ℝ) * Ω = ∑ i, S.frequency i) :
    (∑ i, |Ω - S.flowVelocity (shipmentFlow g) i|) =
      2 * ((∑ i, max 0 (S.frequency i - Ω)) - ∑ i, a i) := by
  calc
    _ = ∑ i, (|Ω - S.frequency i| - a i - c i) :=
      Finset.sum_congr rfl fun i _ ↦ S.shipmentFlow_error h i
    _ = _ := by
      simp only [Finset.sum_sub_distrib]
      rw [S.total_mismatch_eq_twice_supply Ω hΩ, ← S.shipment_balance h]
      ring

/-!
## B. Realization and optimality
-/

/-- Every shipment yields actual phases with exactly the unshipped-supply
error on rooted forest support. -/
lemma shipment_realizes_error {parent : ι → ι} {rank : ι → ℕ}
    (hroot : S.RootedSupport parent rank) {Ω : ℝ} {g : ι → ι → ℝ}
    {a c : ι → ℝ} (h : S.Shipment Ω g a c)
    (hΩ : (Fintype.card ι : ℝ) * Ω = ∑ i, S.frequency i) :
    ∃ θ : ι → ℝ, (∑ i, |Ω - S.phaseVelocity θ i|) =
      2 * ((∑ i, max 0 (S.frequency i - Ω)) - ∑ i, a i) := by
  exact (S.attainable_error_iff_flow hroot Ω _).2
    ⟨shipmentFlow g, S.shipmentFlow_bounded h, S.shipmentFlow_total_error h hΩ⟩

/-- A supplied shipment and matching signed cut certify actual global
optimality. Maximum-flow existence is not asserted. -/
lemma shipment_cut_optimal_phase {parent : ι → ι} {rank : ι → ℕ}
    (hroot : S.RootedSupport parent rank) {Ω : ℝ} {g : ι → ι → ℝ}
    {a c : ι → ℝ} (h : S.Shipment Ω g a c)
    (hΩ : (Fintype.card ι : ℝ) * Ω = ∑ i, S.frequency i) (A : Finset ι)
    (hfit : ((∑ i, max 0 (S.frequency i - Ω)) - ∑ i, a i) =
      |∑ i ∈ A, (Ω - S.frequency i)| - ∑ i ∈ A, ∑ j ∈ Aᶜ, S.coupling i j) :
    ∃ θ : ι → ℝ,
      (∑ i, |Ω - S.phaseVelocity θ i|) =
        2 * ((∑ i, max 0 (S.frequency i - Ω)) - ∑ i, a i) ∧
      ∀ φ : ι → ℝ, (∑ i, |Ω - S.phaseVelocity θ i|) ≤ ∑ i, |Ω - S.phaseVelocity φ i| := by
  have hh := S.shipmentFlow_total_error h hΩ
  rw [hfit] at hh
  obtain ⟨θ, hθ, hopt⟩ := S.cut_optimal_phase_of_flow_witness hroot Ω hΩ A
    (shipmentFlow g) (S.shipmentFlow_bounded h) hh
  exact ⟨θ, by rw [hfit]; exact hθ, hopt⟩

/-!
## C. Exact certificate client
-/

/-- Unit coupling and opposed frequency mismatch. -/
noncomputable def shipmentPair : KuramotoNetwork Bool where
  frequency := fun i ↦ if i then 2 else -2
  coupling := fun _ _ ↦ 1
  coupling_nonneg := fun _ _ ↦ zero_le_one
  coupling_symm := fun _ _ ↦ rfl

/-- A concrete one-unit shipment over the single edge, attaining a
positive cut overload with total absolute residual two. -/
lemma shipmentPair_exact :
    ∃ θ : Bool → ℝ, (∑ i, |shipmentPair.phaseVelocity θ i|) = 2 ∧
      ∀ φ : Bool → ℝ, (∑ i, |shipmentPair.phaseVelocity θ i|) ≤
        ∑ i, |shipmentPair.phaseVelocity φ i| := by
  let g : Bool → Bool → ℝ := fun i j ↦ if i && !j then 1 else 0
  let a : Bool → ℝ := fun i ↦ if i then 1 else 0
  let c : Bool → ℝ := fun i ↦ if i then 0 else 1
  let parent : Bool → Bool := fun _ ↦ true
  let rank : Bool → ℕ := fun i ↦ if i then 0 else 1
  have hroot : shipmentPair.RootedSupport parent rank := by
    constructor
    · intro i hi
      cases i <;> simp [parent, rank] at *
    · intro i j hij _
      cases i <;> cases j <;> simp [parent] at *
  have hu : (Finset.univ : Finset Bool) = {true, false} := by decide
  have h : shipmentPair.Shipment 0 g a c := by
    constructor
    · intro i j
      cases i <;> cases j <;> norm_num [g]
    · intro i j
      cases i <;> cases j <;> norm_num [g, shipmentPair]
    · intro i
      cases i <;> norm_num [a]
    · intro i
      cases i <;> norm_num [a, shipmentPair]
    · intro i
      cases i <;> norm_num [c]
    · intro i
      cases i <;> norm_num [c, shipmentPair]
    · intro i
      cases i <;> norm_num [g, a, c, hu]
  have hm : (Fintype.card Bool : ℝ) * 0 = ∑ i, shipmentPair.frequency i := by
    norm_num [shipmentPair, hu]
  have hcomp : ({true} : Finset Bool)ᶜ = {false} := by decide
  have hfit : ((∑ i, max 0 (shipmentPair.frequency i - 0)) - ∑ i, a i) =
      |∑ i ∈ ({true} : Finset Bool), (0 - shipmentPair.frequency i)| -
        ∑ i ∈ ({true} : Finset Bool), ∑ j ∈ ({true} : Finset Bool)ᶜ,
          shipmentPair.coupling i j := by
    norm_num [shipmentPair, hu, a, hcomp]
  obtain ⟨θ, he, hopt⟩ := shipmentPair.shipment_cut_optimal_phase hroot h hm {true} hfit
  refine ⟨θ, ?_, ?_⟩
  · norm_num [shipmentPair, hu, a, abs_neg] at he ⊢
    exact he
  · intro φ
    simpa only [zero_sub, abs_neg] using hopt φ

end ClassicalMechanics.KuramotoNetwork
