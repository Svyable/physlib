/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.UnboundedFeedback

/-!
# Rewards at unbounded stopping times

A finite deadline approximates the sum of terminal rewards over completed histories.

## i. Overview

The incoming weights are joint message and history masses. A terminal
reward already includes those masses. The reward may be nonlinear in
the posterior, as for information left in a quantum memory.

The finite sum only counts true stops. Its limit exists for every
nonnegative reward bounded per unit mass. Finite mean gives a quantitative
tail estimate using the change in expected length between two deadlines.

## ii. Key results

- `mass_identity` computes the exact missing mass.
- `paid_budget` propagates a one-step budget along all histories.
- `value_tail` bounds terminal contributions after a given deadline.

## iii. Table of contents

- A. Completed histories
- B. Missing mass and convergence

## iv. References

The protocol and truncated means are defined in
`QuantumInfo.Measurements.UnboundedFeedback`.
-/

@[expose] public section
noncomputable section

namespace GuessTrial.OpenSpin.Holevo

open BinaryChannel.Feedback Filter
open scoped Topology

/-! ## A. Completed histories -/

variable {M S : Type*} [Fintype M] (P : Protocol M S)
    (r : S → (M → ℝ) → ℝ)

/-- Sum a mass-weighted reward over histories at which the protocol has
actually stopped by step `n`. Unfinished paths contribute zero. -/
def paid : ℕ → S → (M → ℝ) → ℝ
  | 0, s, w => if P.done s then r s w else 0
  | n + 1, s, w => if P.done s then r s w else
      paid n (P.next s true) (hit w (P.channel s)) +
      paid n (P.next s false) (miss w (P.channel s))

/-- Total reward at genuine terminal histories. -/
def value (s : S) (w : M → ℝ) : ℝ := ⨆ n, paid P r n s w

/-- Incoming mass of a history. -/
def mass (_ : S) (w : M → ℝ) : ℝ := ∑ i, w i

/-- Rewards bounded per unit of incoming mass. -/
def Bounded (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ s w, (∀ i, 0 ≤ w i) → 0 ≤ r s w ∧ r s w ≤ mass s w * C

omit [Fintype M] in
lemma hit_nonneg {w : M → ℝ} (hw : ∀ i, 0 ≤ w i) (p : M → Prob) :
    ∀ i, 0 ≤ hit w p i := fun i ↦ mul_nonneg (hw i) (p i).2.1

omit [Fintype M] in
lemma miss_nonneg {w : M → ℝ} (hw : ∀ i, 0 ≤ w i) (p : M → Prob) :
    ∀ i, 0 ≤ miss w p i := fun i ↦ mul_nonneg (hw i) (sub_nonneg.mpr (p i).2.2)

omit [Fintype M] in
lemma paid_mono (hr : ∀ s w, (∀ i, 0 ≤ w i) → 0 ≤ r s w)
    (s : S) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Monotone (fun n ↦ paid P r n s w) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing s w with
  | zero =>
    simp only [paid]
    split
    · exact le_rfl
    · exact add_nonneg (by split; exact hr _ _ (hit_nonneg hw _); exact le_rfl)
        (by split; exact hr _ _ (miss_nonneg hw _); exact le_rfl)
  | succ n ih =>
    simp only [paid]
    split
    · exact le_rfl
    · exact add_le_add (ih _ _ (hit_nonneg hw _)) (ih _ _ (miss_nonneg hw _))

omit [Fintype M] in
/-- A nonnegative budget that covers stopping and dominates the sum of
the two successor budgets covers every finite deadline. -/
lemma paid_budget (h₀ : ∀ s w, (∀ i, 0 ≤ w i) → 0 ≤ r s w)
    (hs : ∀ s w, (∀ i, 0 ≤ w i) → r (P.next s true) (hit w (P.channel s)) +
      r (P.next s false) (miss w (P.channel s)) ≤ r s w)
    (n : ℕ) (s : S) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) :
    paid P r n s w ≤ r s w := by
  induction n generalizing s w with
  | zero => rw [paid]; split; exact le_rfl; exact h₀ s w hw
  | succ n ih =>
    rw [paid]
    split
    · exact le_rfl
    · exact (add_le_add (ih _ _ (hit_nonneg hw _)) (ih _ _ (miss_nonneg hw _))).trans
        (hs s w hw)

omit [Fintype M] in
lemma paid_le (f : S → (M → ℝ) → ℝ)
    (h : ∀ s w, (∀ i, 0 ≤ w i) → r s w ≤ f s w)
    (n : ℕ) (s : S) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) :
    paid P r n s w ≤ paid P f n s w := by
  induction n generalizing s w with
  | zero => rw [paid, paid]; split; exact h s w hw; exact le_rfl
  | succ n ih =>
    rw [paid, paid]
    split
    · exact h s w hw
    · exact add_le_add (ih _ _ (hit_nonneg hw _)) (ih _ _ (miss_nonneg hw _))

omit [Fintype M] in
lemma paid_linear (f : S → (M → ℝ) → ℝ) (b c : ℝ) (n : ℕ) (s : S) (w : M → ℝ) :
    paid P (fun t v ↦ r t v * b + f t v * c) n s w =
      paid P r n s w * b + paid P f n s w * c := by
  induction n generalizing s w with
  | zero => simp only [paid]; split <;> simp
  | succ n ih =>
    simp only [paid]
    split
    · rfl
    · rw [ih, ih]
      ring

/-! ## B. Missing mass and convergence -/

/-- The missing mass is precisely the probability of taking another reading. -/
lemma mass_identity (n : ℕ) (s : S) (w : M → ℝ) :
    paid P mass n s w = mass s w -
      (length (cut P (n + 1) s) w - length (cut P n s) w) := by
  induction n generalizing s w with
  | zero => simp only [paid, cut]; split <;> simp [length, mass]
  | succ n ih =>
    simp only [paid, cut]
    split
    · simp [length]
    · rw [ih, ih]
      simp only [mass, length, cut]
      linarith only [mass_split w (P.channel s)]

lemma mass_limit (s : S) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hf : IntegrableLength P s w) :
    Tendsto (fun n ↦ paid P mass n s w) atTop (𝓝 (mass s w)) := by
  simp_rw [mass_identity]
  simpa only [sub_zero] using (increment_limit P s w hw hf).const_sub (mass s w)

lemma paid_bound {C : ℝ} (hr : Bounded r C)
    (n : ℕ) (s : S) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) :
    paid P r n s w ≤ mass s w * C := by
  refine (paid_le P r (fun t v ↦ mass t v * C) (fun t v h ↦ (hr.2 t v h).2) n s w hw).trans ?_
  apply paid_budget P _ _ _ n s w hw
  · exact fun _ _ h ↦ mul_nonneg (Finset.sum_nonneg fun i _ ↦ h i) hr.1
  · intro t v _
    simp only [mass, ← add_mul, mass_split, le_refl]

lemma value_limit {C : ℝ} (hr : Bounded r C)
    (s : S) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Tendsto (fun n ↦ paid P r n s w) atTop (𝓝 (value P r s w)) := by
  apply tendsto_atTop_ciSup (paid_mono P r (fun t v h ↦ (hr.2 t v h).1) s w hw)
  refine ⟨mass s w * C, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact paid_bound P r hr n s w hw

/-- Error certificate in terms of the probability of still running. -/
lemma value_tail {C : ℝ} (hr : Bounded r C)
    (s : S) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hf : IntegrableLength P s w) (n : ℕ) :
    value P r s w - paid P r n s w ≤
      (length (cut P (n + 1) s) w - length (cut P n s) w) * C := by
  let f := fun t v ↦ mass t v * C + r t v * (-1)
  have h₀ : ∀ t v, (∀ i, 0 ≤ v i) → 0 ≤ f t v := by
    intro t v hv
    simp only [f, mul_neg, mul_one, ← sub_eq_add_neg]
    exact sub_nonneg.mpr (hr.2 t v hv).2
  have h := ((mass_limit P s w hw hf).mul_const C).add
    ((value_limit P r hr s w hw).mul_const (-1))
  have ht : Tendsto (fun k ↦ paid P f k s w) atTop
      (𝓝 (mass s w * C + value P r s w * (-1))) := by
    simp only [f, paid_linear]
    exact h
  have hle : paid P f n s w ≤ mass s w * C + value P r s w * (-1) :=
    ge_of_tendsto ht ((eventually_ge_atTop n).mono fun _ h ↦ paid_mono P f h₀ s w hw h)
  simp only [f, paid_linear, mass_identity] at hle
  linarith only [hle]

end GuessTrial.OpenSpin.Holevo

end
