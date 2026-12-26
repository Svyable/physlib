/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import QuantumInfo.Measurements.SpinNetworkCapacity

/-!
# Positive dynamics on an open spin network

A drift and a finite family of quantum jumps generate a positive continuous-time semigroup.

## i. Overview

The density matrix evolves by left multiplication by a drift, right
multiplication by its adjoint and a sum of jump conjugations. The drift
can include loss from the observed system. No trace constraint is imposed
at this level. Completing a square gives positive maps after adding a
small perturbation and a scalar shift. The shift factors out of the
exponential. The positive cone is closed as the perturbation goes to zero.

## ii. Key results

- `positive_limit` gives a sufficient criterion for a positive exponential.
- `flow_add` and `flow_deriv` give the semigroup law and evolution equation.
- `flow_positive` proves preservation of positive semidefiniteness at all nonnegative times.

## iii. Table of contents

- A. Positive exponentials
- B. Open evolution

## iv. References

Operator exponentiation uses `Mathlib.Analysis.SpecialFunctions.Exponential`.
The intended spin space is the one in `QuantumInfo.Measurements.AnisotropicSpinNetwork`.
-/

@[expose] public section
noncomputable section

namespace GuessTrial.OpenSpin

open Matrix NormedSpace Filter
open scoped Matrix.Norms.Elementwise ComplexOrder Topology

/-! ## A. Positive exponentials -/

/-- An operator on the finite spin space. -/
abbrev Op (D : Type*) := Matrix D D ℂ

/-- Use the norm-induced topology on both copies of a space. -/
abbrev Endo (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] V

/-- Continuous real-linear action on density matrices. -/
abbrev Map (D : Type*) [Fintype D] := Endo (Op D)

variable {D : Type*} [Fintype D]

local instance : NormedAlgebra ℚ (Map D) := .restrictScalars ℚ ℝ _

/-- The positive cone is invariant under a map. -/
def Preserves (A : Map D) : Prop := ∀ ρ, PosSemidef ρ → PosSemidef (A ρ)

lemma exp_positive {A : Map D} (h : Preserves A) : Preserves (exp A) := by
  intro ρ hρ
  have hn (n : ℕ) : PosSemidef ((A ^ n) ρ) := by
    induction n with
    | zero => simpa using hρ
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact h _ ih
  have hs := exp_series_hasSum_exp' (𝕂 := ℝ) A
  have hh : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • (A ^ n) ρ : Op D)) (exp A ρ) := by
    have hv : Continuous (fun B : Map D ↦ B ρ) := continuous_id.clm_apply continuous_const
    have hel := (hv.tendsto _).comp hs
    unfold HasSum
    simpa only [Function.comp_def, sum_apply, smul_apply] using! hel
  apply PosSemidef.of_hasSum hh
  intro n
  exact (hn n).smul (by positivity : 0 ≤ (n.factorial : ℝ)⁻¹)

lemma scalar_exp (c : ℝ) :
    exp (c • (1 : Map D)) = Real.exp c • (1 : Map D) := by
  rw [Real.exp_eq_exp_ℝ, ← Algebra.algebraMap_eq_smul_one,
    ← Algebra.algebraMap_eq_smul_one, algebraMap_exp_comm]

/-- Subtracting a scalar loss preserves positivity of the exponential. -/
lemma shifted {A : Map D} (c : ℝ) (h : Preserves (A + c • (1 : Map D))) :
    Preserves (exp A) := by
  have he : exp A = exp (A + c • (1 : Map D)) * exp ((-c) • (1 : Map D)) := by
    rw [← exp_add_of_commute ((Commute.one_right _).smul_right _), neg_smul,
      add_neg_cancel_right]
  rw [he, scalar_exp]
  intro ρ hρ
  exact exp_positive h _ (hρ.smul (Real.exp_pos _).le)

/-- A vanishing perturbation and a possibly divergent scalar shift suffice.
The closed cone argument concerns the unshifted exponential. -/
lemma positive_limit (A Q : Map D)
    (h : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, Preserves (A + ε • Q + c • (1 : Map D))) :
    Preserves (exp A) := by
  intro ρ hρ
  have hc : Continuous (fun ε : ℝ ↦ exp (A + ε • Q) ρ) :=
    (exp_continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
      continuous_const
  have ht := hc.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  simp only [zero_smul, add_zero] at ht
  apply isClosed_setOfPred_posSemidef.mem_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨c, he⟩ := h ε hε
  exact shifted c he ρ hρ

/-! ## B. Open evolution -/

variable {J : Type*} [Fintype J]

/-- One jump term. -/
def sandwich (K : Op D) : Map D where
  toFun ρ := K * ρ * Kᴴ
  map_add' x y := by rw [mul_add, add_mul]
  map_smul' c x := by simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]
  cont := by fun_prop

/-- Drift plus arbitrary internal quantum jumps. -/
def generator (K : Op D) (L : J → Op D) : Map D where
  toFun ρ := K * ρ + ρ * Kᴴ + ∑ j, sandwich (L j) ρ
  map_add' x y := by
    simp only [mul_add, add_mul, map_add, Finset.sum_add_distrib]
    abel
  map_smul' c x := by
    simp only [mul_smul_comm, smul_mul_assoc, map_smul, RingHom.id_apply, smul_add,
      Finset.smul_sum]
  cont := by fun_prop

/-- Evolution of the surviving spin density. -/
def flow (K : Op D) (L : J → Op D) (t : ℝ) : Map D := exp (t • generator K L)

lemma flow_zero (K : Op D) (L : J → Op D) (ρ : Op D) : flow K L 0 ρ = ρ := by
  simp [flow]

lemma flow_add (K : Op D) (L : J → Op D) (t s : ℝ) (ρ : Op D) :
    flow K L (t + s) ρ = flow K L t (flow K L s ρ) := by
  rw [flow, add_smul, exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _)]
  rfl

lemma flow_deriv (K : Op D) (L : J → Op D) (ρ : Op D) (t : ℝ) :
    HasDerivAt (fun u ↦ flow K L u ρ) (generator K L (flow K L t ρ)) t := by
  have h := (hasDerivAt_exp_smul_const' (generator K L) t).clm_apply (hasDerivAt_const t ρ)
  simpa only [map_zero, add_zero, mul_apply_eq_comp] using! h

variable [DecidableEq D]

/-- Completing a square puts the drift and an arbitrarily small quadratic
perturbation into a positive map after a scalar shift. -/
lemma square (K : Op D) (L : J → Op D) {ε : ℝ} (hε : 0 < ε) (ρ : Op D) :
    generator K L ρ + ε • sandwich K ρ + ε⁻¹ • ρ =
      ε⁻¹ • sandwich (1 + ε • K) ρ + ∑ j, sandwich (L j) ρ := by
  change K * ρ + ρ * Kᴴ + (∑ j, sandwich (L j) ρ) + ε • (K * ρ * Kᴴ) + ε⁻¹ • ρ =
    ε⁻¹ • ((1 + ε • K) * ρ * (1 + ε • K)ᴴ) + _
  simp only [conjTranspose_add, conjTranspose_one, conjTranspose_smul, star_trivial,
    mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add,
    inv_smul_smul₀ hε.ne']
  abel

/-- No commutation between Hamiltonian, recombination channels or internal
jump operators is required. -/
lemma flow_positive (K : Op D) (L : J → Op D) {t : ℝ} (ht : 0 ≤ t) :
    Preserves (flow K L t) := by
  apply positive_limit (t • generator K L) (t • sandwich K)
  intro ε hε
  refine ⟨t * ε⁻¹, ?_⟩
  intro ρ hρ
  change PosSemidef (t • generator K L ρ + ε • t • sandwich K ρ + (t * ε⁻¹) • ρ)
  rw [smul_comm ε t, mul_smul, ← smul_add, ← smul_add, square K L hε]
  apply PosSemidef.smul _ ht
  exact ((hρ.mul_mul_conjTranspose_same _).smul (inv_nonneg.mpr hε.le)).add
    (posSemidef_sum _ fun j _ ↦ hρ.mul_mul_conjTranspose_same (L j))

end GuessTrial.OpenSpin

end
