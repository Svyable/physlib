/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.ClassicalMechanics.Kuramoto.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Cut obstructions to frequency locking

A necessary condition for a finite network to rotate at a common frequency.

## i. Overview

Internal interactions cancel on any group of oscillators. Only edges crossing the
cut can supply the group's net mismatch. The converse is not asserted.

## ii. Key results

- `cut_balance`: exact cancellation of internal flows.
- `locked_cut_le`: capacity bound for any locked state.
- `no_lock_of_overloaded_cut`: a phase-independent obstruction.
- `twice_cut_overload_le`: total velocity-error certificate at the mean rate.
- `twice_cut_overload_sharp`: positive-overload equality example.

## iii. Table of contents

- A. Velocity and cut balance
- B. Capacity obstruction

## iv. References

The model and normalization are those of `Physlib.ClassicalMechanics.Kuramoto.Basic`.
-/

@[expose] public section

namespace ClassicalMechanics.KuramotoNetwork

variable {ι : Type} [Fintype ι] (S : KuramotoNetwork ι)

/-!
## A. Velocity and cut balance
-/

/-- The common velocity of a locked configuration is fixed by the natural frequencies. -/
lemma locked_frequency (θ : ι → ℝ) (Ω : ℝ) (h : ∀ i, S.phaseVelocity θ i = Ω) :
    (Fintype.card ι : ℝ) * Ω = ∑ i, S.frequency i := by
  simpa only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using S.sum_phaseVelocity θ

variable [DecidableEq ι]

/-- Net inflow across a cut equals the sum of the individual velocity corrections. -/
lemma cut_balance (θ : ι → ℝ) (A : Finset ι) :
    ∑ i ∈ A, (S.phaseVelocity θ i - S.frequency i) =
      ∑ i ∈ A, ∑ j ∈ Aᶜ, S.coupling i j * Real.sin (θ j - θ i) := by
  let f := fun i j => S.coupling i j * Real.sin (θ j - θ i)
  have hskew (i j : ι) : f i j = -f j i := by
    dsimp [f]
    rw [S.coupling_symm i j, ← neg_sub (θ i) (θ j), Real.sin_neg, mul_neg]
  have hz : ∑ i ∈ A, ∑ j ∈ A, f i j = 0 := by
    have he : (∑ i ∈ A, ∑ j ∈ A, f i j) = -(∑ i ∈ A, ∑ j ∈ A, f i j) := by
      calc
        _ = ∑ i ∈ A, ∑ j ∈ A, f j i := Finset.sum_comm
        _ = ∑ i ∈ A, ∑ j ∈ A, -f i j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hskew j i
        _ = _ := by simp only [Finset.sum_neg_distrib]
    linarith
  calc
    _ = ∑ i ∈ A, ((∑ j ∈ A, f i j) + ∑ j ∈ Aᶜ, f i j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_add_sum_compl A (f i)]
      simp only [phaseVelocity, add_sub_cancel_left, f]
    _ = _ := by rw [Finset.sum_add_distrib, hz, zero_add]

/-!
## B. Capacity obstruction
-/

/-- Capacity bounds the net velocity correction even away from equilibrium. -/
lemma velocity_correction_le (θ : ι → ℝ) (A : Finset ι) :
    |∑ i ∈ A, (S.phaseVelocity θ i - S.frequency i)| ≤
      ∑ i ∈ A, ∑ j ∈ Aᶜ, S.coupling i j := by
  have hb := S.cut_balance θ A
  rw [hb]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (S.coupling_nonneg i j)]
  exact mul_le_of_le_one_right (S.coupling_nonneg i j) (Real.abs_sin_le_one _)

/-- A cut gives a lower bound on the error of any proposed rotation rate. -/
lemma cut_error_le (θ : ι → ℝ) (Ω : ℝ) (A : Finset ι) :
    |∑ i ∈ A, (Ω - S.frequency i)| ≤
      (∑ i ∈ A, |Ω - S.phaseVelocity θ i|) + ∑ i ∈ A, ∑ j ∈ Aᶜ, S.coupling i j := by
  have he : (∑ i ∈ A, (Ω - S.frequency i)) =
      (∑ i ∈ A, (Ω - S.phaseVelocity θ i)) +
      ∑ i ∈ A, (S.phaseVelocity θ i - S.frequency i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (sub_add_sub_cancel _ _ _).symm
  rw [he]
  exact (abs_add_le _ _).trans
    (add_le_add (Finset.abs_sum_le_sum_abs _ _) (S.velocity_correction_le θ A))

/-- At the mean rate the two sides have opposite net errors. Every unit
of cut overload therefore forces at least two units of total absolute error. -/
lemma twice_cut_overload_le (θ : ι → ℝ) (Ω : ℝ)
    (hΩ : (Fintype.card ι : ℝ) * Ω = ∑ i, S.frequency i) (A : Finset ι) :
    2 * (|∑ i ∈ A, (Ω - S.frequency i)| - ∑ i ∈ A, ∑ j ∈ Aᶜ, S.coupling i j) ≤
      ∑ i, |Ω - S.phaseVelocity θ i| := by
  have hz : (∑ i ∈ A, (Ω - S.frequency i)) +
      (∑ i ∈ Aᶜ, (Ω - S.frequency i)) = 0 := by
    rw [Finset.sum_add_sum_compl A (fun i => Ω - S.frequency i),
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hΩ, sub_self]
  have hcap : (∑ i ∈ Aᶜ, ∑ j ∈ A, S.coupling i j) =
      ∑ i ∈ A, ∑ j ∈ Aᶜ, S.coupling i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => S.coupling_symm j i
  have hc := S.cut_error_le θ Ω Aᶜ
  rw [compl_compl, hcap, show (∑ i ∈ Aᶜ, (Ω - S.frequency i)) =
    -(∑ i ∈ A, (Ω - S.frequency i)) by linarith, abs_neg] at hc
  rw [← Finset.sum_add_sum_compl A (fun i => |Ω - S.phaseVelocity θ i|)]
  linarith only [hc, S.cut_error_le θ Ω A]

/-- In any locked configuration the mismatch on every cut fits its coupling capacity. -/
lemma locked_cut_le (θ : ι → ℝ) (Ω : ℝ) (h : ∀ i, S.phaseVelocity θ i = Ω)
    (A : Finset ι) :
    |∑ i ∈ A, (Ω - S.frequency i)| ≤ ∑ i ∈ A, ∑ j ∈ Aᶜ, S.coupling i j := by
  simpa only [h] using S.velocity_correction_le θ A

/-- A single overloaded cut rules out a common velocity at every phase configuration. -/
lemma no_lock_of_overloaded_cut [Nonempty ι] (A : Finset ι)
    (hover : (∑ i ∈ A, ∑ j ∈ Aᶜ, S.coupling i j) <
      |∑ i ∈ A, ((∑ k, S.frequency k) / (Fintype.card ι : ℝ) - S.frequency i)|) :
    ¬ ∃ (θ : ι → ℝ) (Ω : ℝ), ∀ i, S.phaseVelocity θ i = Ω := by
  rintro ⟨θ, Ω, h⟩
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he : (∑ k, S.frequency k) / (Fintype.card ι : ℝ) = Ω := by
    apply (div_eq_iff hc).2
    rw [mul_comm Ω, S.locked_frequency θ Ω h]
  rw [he] at hover
  exact (not_lt_of_ge (S.locked_cut_le θ Ω h A)) hover

/-- A unit coupling between frequencies ±2 attains the factor two with
positive overload. The phase difference is a quarter turn. -/
lemma twice_cut_overload_sharp :
    ∃ (T : KuramotoNetwork Bool) (φ : Bool → ℝ) (A : Finset Bool),
      (∑ i, T.frequency i) = 0 ∧
      |∑ i ∈ A, ((0 : ℝ) - T.frequency i)| - (∑ i ∈ A, ∑ j ∈ Aᶜ, T.coupling i j) = 1 ∧
      (∑ i, |(0 : ℝ) - T.phaseVelocity φ i|) = 2 := by
  let T : KuramotoNetwork Bool :=
    { frequency := fun i => if i then 2 else -2
      coupling := fun _ _ => 1
      coupling_nonneg := fun _ _ => zero_le_one
      coupling_symm := fun _ _ => rfl }
  let φ : Bool → ℝ := fun i => if i then Real.pi / 2 else 0
  have hu : (Finset.univ : Finset Bool) = {true, false} := by decide
  have hc : ({true} : Finset Bool)ᶜ = {false} := by decide
  refine ⟨T, φ, {true}, ?_, ?_, ?_⟩
  · norm_num [hu, T]
  · rw [hc]
    norm_num [T]
  · norm_num [hu, phaseVelocity, T, φ, Real.sin_neg, Real.sin_pi_div_two]

end ClassicalMechanics.KuramotoNetwork
