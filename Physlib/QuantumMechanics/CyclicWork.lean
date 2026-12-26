/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# Work extraction from a ground state

A finite protocol can change the energy function between its endpoints.

## i. Overview

The state space can consist of normalized quantum states, ensembles or classical configurations.
At each step the external drive supplies energy, a load takes work and a loss channel carries
energy away. The auxiliary energy includes any controller or memory. The energy function must
account for interaction energy if the subsystems are coupled. All quantities use the same units.
A cyclic drive restores the energy function. The system state need not return.

## ii. Key results

- `netWork_eq` accounts for auxiliary depletion and losses on any prefix.
- `cyclic_bound` bounds net extracted work by the initial excitation energy.
- `vacuum_bound` and `vacuum_eq_iff` give the sharp ground-state result.

## iii. Table of contents

- A. Local energy balance
- B. Cyclic protocols

## iv. References

- None.
-/

@[expose] public section

namespace QuantumMechanics

/-!
## A. Local energy balance
-/

/-- Energy accounting for a sequence of operations on states of type `S`.
The balance at step `i` concerns the transition from `i` to `i + 1`. -/
structure WorkProtocol (S : Type*) where
  /-- Energy function at each time. -/
  energy : ℕ → S → ℝ
  /-- State at each time. -/
  state : ℕ → S
  /-- Energy stored in the auxiliary system. -/
  auxiliary : ℕ → ℝ
  /-- Work supplied by the drive at each step. -/
  drive : ℕ → ℝ
  /-- Work received by the load at each step. -/
  load : ℕ → ℝ
  /-- Energy irreversibly lost at each step. -/
  loss : ℕ → ℝ
  /-- Local first law for the system and auxiliary together. -/
  balance : ∀ i, energy i (state i) + auxiliary i + drive i =
    energy (i + 1) (state (i + 1)) + auxiliary (i + 1) + load i + loss i

namespace WorkProtocol

variable {S : Type*} (P : WorkProtocol S) (N : ℕ)

/-- Work delivered to the load in excess of the external drive. -/
noncomputable def netWork : ℝ := ∑ i ∈ Finset.range N, (P.load i - P.drive i)

/-- Exact work accounting before imposing a return condition on the drive or auxiliary. -/
lemma netWork_eq :
    P.netWork N = P.energy 0 (P.state 0) - P.energy N (P.state N) +
      (P.auxiliary 0 - P.auxiliary N) - ∑ i ∈ Finset.range N, P.loss i := by
  unfold netWork
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    linarith only [P.balance n]

/-!
## B. Cyclic protocols
-/

/-- With a restored energy function, net work plus losses and auxiliary recharge
cannot exceed the energy initially available above any lower bound. -/
lemma cyclic_bound (floorEnergy : ℝ) (hfloor : ∀ s, floorEnergy ≤ P.energy 0 s)
    (hcycle : P.energy N = P.energy 0) :
    P.netWork N + (∑ i ∈ Finset.range N, P.loss i) + (P.auxiliary N - P.auxiliary 0) ≤
      P.energy 0 (P.state 0) - floorEnergy := by
  rw [netWork_eq, hcycle]
  linarith only [hfloor (P.state N)]

/-- Starting in any ground state, a cyclic drive cannot yield positive net work
without depleting an auxiliary or importing energy through the loss channel. -/
lemma vacuum_bound (hground : ∀ s, P.energy 0 (P.state 0) ≤ P.energy 0 s)
    (hcycle : P.energy N = P.energy 0) (haux : P.auxiliary 0 ≤ P.auxiliary N)
    (hloss : ∀ i < N, 0 ≤ P.loss i) : P.netWork N ≤ 0 := by
  have hsum := Finset.sum_nonneg (s := Finset.range N) fun i hi ↦
    hloss i (Finset.mem_range.mp hi)
  linarith only [P.cyclic_bound N _ hground hcycle, haux, hsum]

/-- Break-even requires a final ground state, no change in auxiliary energy
and zero loss at every step. Degenerate ground states are allowed. -/
lemma vacuum_eq_iff (hground : ∀ s, P.energy 0 (P.state 0) ≤ P.energy 0 s)
    (hcycle : P.energy N = P.energy 0) (haux : P.auxiliary 0 ≤ P.auxiliary N)
    (hloss : ∀ i < N, 0 ≤ P.loss i) :
    P.netWork N = 0 ↔ P.energy 0 (P.state N) = P.energy 0 (P.state 0) ∧
      P.auxiliary N = P.auxiliary 0 ∧ ∀ i < N, P.loss i = 0 := by
  have hn : ∀ i ∈ Finset.range N, 0 ≤ P.loss i := fun i hi ↦ hloss i (Finset.mem_range.mp hi)
  have hz := Finset.sum_eq_zero_iff_of_nonneg hn
  simp only [Finset.mem_range] at hz
  rw [netWork_eq, hcycle, ← hz]
  have hg := hground (P.state N)
  have hs := Finset.sum_nonneg hn
  constructor
  · intro h
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨he, ha, hl⟩
    rw [he, ha, hl]
    simp

end WorkProtocol
end QuantumMechanics
