/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.POVM
public import QuantumInfo.States.Mixed.TraceDistance

/-!
# Trace distance under measurements

## i. Overview

The difference of two normalized states splits into positive and negative
Hermitian parts of equal trace. The common trace is their trace distance.
For a POVM, applying each effect to the two parts bounds individual outcome
probability differences, and summing all effects gives the classical total
variation bound.

This proves the standard finite-dimensional measurement contraction
inequality and uses the existing `POVM.measure` distribution.

## ii. Key results

- `TrDistance.split`: both nonnegative parts have trace equal to the trace distance.
- `POVM.measure_abs_sub_le`: the error of each outcome probability.
- `POVM.measure_totalVariation_le`: contraction of classical total variation.

## iii. Table of contents

- A. Equal-trace spectral parts
- B. POVM probability bounds

## iv. References

- Nielsen and Chuang, *Quantum Computation and Quantum Information*, Section 9.2.1.
-/

@[expose] public section

noncomputable section

open BigOperators
open scoped Matrix MatrixOrder ComplexOrder RealInnerProductSpace

variable {d : Type*} [Fintype d] [DecidableEq d]

/-! ## A. Equal-trace spectral parts -/

namespace TrDistance

/-- The positive and negative parts of the difference of normalized
mixed states each have trace equal to the trace distance. -/
lemma split (ρ σ : MState d) :
    ∃ P N : HermitianMat d ℂ, 0 ≤ P ∧ 0 ≤ N ∧
      ρ.M - σ.M = P - N ∧
      P.trace = TrDistance ρ σ ∧ N.trace = TrDistance ρ σ := by
  let A := ρ.M - σ.M
  let P := A.cfc (fun x : ℝ => max x 0)
  let N := A.cfc (fun x : ℝ => max (-x) 0)
  have hP : 0 ≤ P := (HermitianMat.cfc_nonneg_iff A _).mpr (fun _ => le_max_right _ _)
  have hN : 0 ≤ N := (HermitianMat.cfc_nonneg_iff A _).mpr (fun _ => le_max_right _ _)
  have hfun : (fun x : ℝ => max x 0 - max (-x) 0) = id := by
    funext x
    by_cases hx : 0 ≤ x
    · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    · have hx' : x ≤ 0 := le_of_not_ge hx
      simp [max_eq_right hx', max_eq_left (neg_nonneg.mpr hx')]
  have hA : A = P - N := by
    calc
      A = A.cfc id := (HermitianMat.cfc_id A).symm
      _ = A.cfc (fun x : ℝ => max x 0 - max (-x) 0) := by rw [hfun]
      _ = P - N := HermitianMat.cfc_sub_apply A _ _
  have hzero : A.trace = 0 := by simp [A, HermitianMat.trace_sub]
  have heq : P.trace = N.trace := by
    have h := congrArg HermitianMat.trace hA
    rw [hzero, HermitianMat.trace_sub] at h
    linarith
  have hd : TrDistance ρ σ = (1 / 2 : ℝ) * ∑ j, |A.H.eigenvalues j| := by
    unfold TrDistance
    change (1 / 2 : ℝ) * A.mat.traceNorm = _
    rw [Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues A.H]
    rfl
  have hsum : P.trace + N.trace = 2 * TrDistance ρ σ := by
    unfold P N
    rw [HermitianMat.trace_cfc_eq, HermitianMat.trace_cfc_eq, hd, ← Finset.sum_add_distrib]
    have hpoint (x : ℝ) : max x 0 + max (-x) 0 = |x| := by
      by_cases hx : 0 ≤ x
      · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), abs_of_nonneg hx]
      · have hx' : x ≤ 0 := le_of_not_ge hx
        simp [max_eq_right hx', max_eq_left (neg_nonneg.mpr hx'), abs_of_nonpos hx']
    simp_rw [hpoint]
    ring
  exact ⟨P, N, hP, hN, hA, by linarith, by linarith⟩

end TrDistance

/-! ## B. POVM probability bounds -/

namespace POVM

variable {X : Type*} [Fintype X]

private lemma effect_le_one (Λ : POVM X d) (x : X) : Λ.mats x ≤ 1 := by
  classical
  rw [← Λ.normalized]
  exact Finset.single_le_sum (fun y _ => Λ.nonneg y) (Finset.mem_univ x)

/-- Each POVM outcome probability moves by at most the input trace
distance. -/
lemma measure_abs_sub_le (Λ : POVM X d) (ρ σ : MState d) (x : X) :
    |((Λ.measure ρ x : Prob) : ℝ) - ((Λ.measure σ x : Prob) : ℝ)| ≤ TrDistance ρ σ := by
  obtain ⟨P, N, hP, hN, hA, hPt, hNt⟩ := TrDistance.split ρ σ
  change |⟪Λ.mats x, ρ.M⟫ - ⟪Λ.mats x, σ.M⟫| ≤ _
  rw [← HermitianMat.inner_sub_left, hA, HermitianMat.inner_sub_left]
  have hp0 := HermitianMat.inner_ge_zero (Λ.nonneg x) hP
  have hn0 := HermitianMat.inner_ge_zero (Λ.nonneg x) hN
  have hp : ⟪Λ.mats x, P⟫ ≤ P.trace := by
    rw [← HermitianMat.one_inner]
    exact HermitianMat.inner_mono' hP (effect_le_one Λ x)
  have hn : ⟪Λ.mats x, N⟫ ≤ N.trace := by
    rw [← HermitianMat.one_inner]
    exact HermitianMat.inner_mono' hN (effect_le_one Λ x)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The sum of absolute probability errors is bounded by twice trace
distance; all outcomes share the same positive/negative mass budget. -/
lemma sum_abs_measure_sub_le (Λ : POVM X d) (ρ σ : MState d) :
    (∑ x, |((Λ.measure ρ x : Prob) : ℝ) - ((Λ.measure σ x : Prob) : ℝ)|) ≤
      2 * TrDistance ρ σ := by
  obtain ⟨P, N, hP, hN, hA, hPt, hNt⟩ := TrDistance.split ρ σ
  have hp (x : X) :
      |((Λ.measure ρ x : Prob) : ℝ) - ((Λ.measure σ x : Prob) : ℝ)| ≤
        ⟪Λ.mats x, P⟫ + ⟪Λ.mats x, N⟫ := by
    change |⟪Λ.mats x, ρ.M⟫ - ⟪Λ.mats x, σ.M⟫| ≤ _
    rw [← HermitianMat.inner_sub_left, hA, HermitianMat.inner_sub_left]
    have hp0 := HermitianMat.inner_ge_zero (Λ.nonneg x) hP
    have hn0 := HermitianMat.inner_ge_zero (Λ.nonneg x) hN
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsum (A : HermitianMat d ℂ) : ∑ x, ⟪Λ.mats x, A⟫ = A.trace := by
    rw [← sum_inner, Λ.normalized, HermitianMat.one_inner]
  calc
    _ ≤ ∑ x, (⟪Λ.mats x, P⟫ + ⟪Λ.mats x, N⟫) :=
      Finset.sum_le_sum fun x _ => hp x
    _ = 2 * TrDistance ρ σ := by
      rw [Finset.sum_add_distrib, hsum, hsum, hPt, hNt]
      ring

/-- Measurement does not increase the distance between states: half the sum of the
absolute outcome-probability differences (classical total variation) is at most
the input trace distance. -/
lemma measure_totalVariation_le (Λ : POVM X d) (ρ σ : MState d) :
    (1 / 2 : ℝ) * ∑ x, |((Λ.measure ρ x : Prob) : ℝ) -
      ((Λ.measure σ x : Prob) : ℝ)| ≤ TrDistance ρ σ := by
  linarith [sum_abs_measure_sub_le Λ ρ σ]

end POVM
