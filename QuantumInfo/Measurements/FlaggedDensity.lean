/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.AffineHolevo
public import QuantumInfo.Measurements.EnsembleProcessing

/-!
# A density operator for recombination loss

Represent a live memory and its missing trace by a normalized state.

## i. Overview

The absorbing state is orthogonal to every live mode. The characteristic
polynomial gives the entropy formula without fixing an eigenvalue order.
The argument keeps the original trace on each terminal history and
allows arbitrary coherence inside the surviving block.

## ii. Key results

- `attach_entropy` computes the spectrum contribution of recombination.
- `chi_scale` identifies the path reward with the normalized entropy gap.
- `chi_prior` bounds that reward by the available label uncertainty.

## iii. Table of contents

- A. Spectral identities
- B. Normalized absorbing extension
- C. Arbitrary path mass

## iv. References

The spectral theorem and block determinant identities in Mathlib.
-/

@[expose] public section

noncomputable section

namespace GuessTrial.OpenSpin.Holevo

open Matrix Real
open scoped ComplexOrder

variable {D M : Type*} [Fintype D] [DecidableEq D] [Fintype M]

/-! ## A. Spectral identities -/

lemma entropy_roots {X : Op D} (h : PosSemidef X) :
    entropy X h = (X.charpoly.roots.map (fun z ↦ negMulLog z.re)).sum := by
  rw [h.1.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  rfl

/-- Adding a single absorbing sector appends its probability to the spectrum. -/
def attachLoss (X : Op D) (p : ℝ) : Op (D ⊕ Unit) :=
  fromBlocks X 0 0 (diagonal (fun _ : Unit ↦ (p : ℂ)))

omit [DecidableEq D] in
lemma attach_positive {X : Op D} (h : PosSemidef X) {p : ℝ} (hp : 0 ≤ p) :
    PosSemidef (attachLoss X p) := by
  have hy : PosSemidef (diagonal (fun _ : Unit ↦ (p : ℂ))) :=
    posSemidef_diagonal_iff.mpr (fun _ ↦ by simp [hp])
  rw [attachLoss, posSemidef_iff_dotProduct_mulVec]
  constructor
  · rw [IsHermitian, fromBlocks_conjTranspose, h.1.eq, hy.1.eq,
      conjTranspose_zero, conjTranspose_zero]
  · intro v
    have he : star v = Sum.elim (star (v ∘ Sum.inl)) (star (v ∘ Sum.inr)) := by
      funext i
      cases i <;> rfl
    rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add, he,
      sumElim_dotProduct_sumElim]
    exact add_nonneg ((posSemidef_iff_dotProduct_mulVec.mp h).2 _)
      ((posSemidef_iff_dotProduct_mulVec.mp hy).2 _)

lemma attach_entropy {X : Op D} (h : PosSemidef X) {p : ℝ} (hp : 0 ≤ p) :
    entropy (attachLoss X p) (attach_positive h hp) = entropy X h + negMulLog p := by
  rw [entropy_roots, entropy_roots h, attachLoss, charpoly_fromBlocks_zero₁₂,
    Polynomial.roots_mul (mul_ne_zero (charpoly_monic _).ne_zero (charpoly_monic _).ne_zero),
    Multiset.map_add, Multiset.sum_add]
  simp [charpoly_diagonal]

/-- Scaling a live block by a path probability keeps the mass entropy term. -/
lemma entropy_scale {X : Op D} (h : PosSemidef X) {c : ℝ} (hc : 0 ≤ c) :
    entropy (c • X) (h.smul hc) = (trace X).re * negMulLog c + c * entropy X h := by
  have he : (c • X).charpoly =
      (diagonal (fun i ↦ ((c * h.1.eigenvalues i : ℝ) : ℂ))).charpoly := by
    conv_lhs => rw [h.1.spectral_theorem, Unitary.conjStarAlgAut_apply, ← smul_mul_assoc,
      ← mul_smul_comm, charpoly_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul,
      ← diagonal_smul]
    congr 2
    funext i
    simp [Complex.real_smul]
  rw [entropy_roots, he, charpoly_diagonal, Polynomial.roots_prod]
  · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.map_map]
    change (∑ i, negMulLog (c * h.1.eigenvalues i)) = _
    simp only [negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      eigen_sum h, entropy]
  · exact Finset.prod_ne_zero_iff.mpr (fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)


lemma flagged_scale {X : Op D} (h : PosSemidef X) {c : ℝ} (hc : 0 ≤ c) :
    flagged (c • X) (h.smul hc) c = negMulLog c + c * flagged X h 1 := by
  rw [flagged, flagged, entropy_scale h hc, trace_smul, Complex.real_smul,
    Complex.re_ofReal_mul, show c - c * (trace X).re = c * (1 - (trace X).re) by ring,
    negMulLog_mul]
  ring

/-! ## B. Normalized absorbing extension -/

/-- Put missing trace in an orthogonal, one-dimensional absorbing mode. -/
def density (x : Memory D) : MState (D ⊕ Unit) where
  M := ⟨attachLoss x.live (1 - (alive x : ℝ)),
    (attach_positive x.positive (sub_nonneg.mpr (alive x).2.2)).1⟩
  nonneg := HermitianMat.zero_le_iff.mpr
    (attach_positive x.positive (sub_nonneg.mpr (alive x).2.2))
  tr := by
    change (trace (attachLoss x.live (1 - (trace x.live).re))).re = 1
    simp [attachLoss, trace_fromBlocks, trace_diagonal]

lemma state_entropy (ρ : MState D) : Sᵥₙ ρ = entropy ρ.m ρ.psd := rfl

lemma extension_entropy (ρ : MState (D ⊕ Unit)) {X : Op D} (h : PosSemidef X)
    (hp : (trace X).re ≤ 1) (he : ρ.m = attachLoss X (1 - (trace X).re)) :
    Sᵥₙ ρ = flagged X h 1 := by
  rw [state_entropy, entropy_roots, he, ← entropy_roots (attach_positive h (sub_nonneg.mpr hp))]
  exact attach_entropy h (sub_nonneg.mpr hp)

variable (x : M → Memory D) (μ : ProbDistribution M)

lemma average_density :
    (average μ (fun i ↦ density (x i))).m =
      attachLoss (pool x (fun i ↦ (μ i : ℝ))) (1 - liveMass x (fun i ↦ (μ i : ℝ))) := by
  change (∑ i, (μ i : ℝ) • (density (x i)).M).mat = _
  rw [HermitianMat.mat_finset_sum]
  simp only [HermitianMat.mat_smul]
  change (∑ i, (μ i : ℝ) • attachLoss (x i).live (1 - (alive (x i) : ℝ))) = _
  have hμ : ∑ i, ((μ i : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_sum, μ.normalized, Complex.ofReal_one]
  apply Matrix.ext
  rintro (i | ⟨⟩) (j | ⟨⟩) <;>
    simp [attachLoss, pool, Matrix.sum_apply, liveMass,
      Complex.real_smul, mul_sub, Finset.sum_sub_distrib, hμ]

lemma chi_normalized :
    chi x (fun i ↦ (μ i : ℝ)) = quantumGap μ (fun i ↦ density (x i)) := by
  have hw (i : M) := (μ i).2.1
  have ht := live_le x _ hw
  rw [μ.normalized] at ht
  have ha := average_density x μ
  rw [← pool_trace] at ht ha
  have he (i : M) : Sᵥₙ (density (x i)) = flagged (x i).live (x i).positive 1 :=
    extension_entropy _ _ (x i).bounded rfl
  rw [chi, dite_eq_left hw, μ.normalized, negMulLog_one, sub_zero, quantumGap,
    extension_entropy _ (pool_positive x _ hw) ht ha]
  simp only [he]

/-! ## C. Arbitrary path mass -/

/-- The subnormalized charge is exactly the mass times the quantum gap.
This identity includes zero-mass histories. -/
lemma chi_scale {c : ℝ} (hc : 0 ≤ c) :
    chi x (fun i ↦ c * (μ i : ℝ)) = c * quantumGap μ (fun i ↦ density (x i)) := by
  have hw (i : M) := (μ i).2.1
  have he : pool x (fun i ↦ c * (μ i : ℝ)) = c • pool x (fun i ↦ (μ i : ℝ)) := by
    simp only [pool, Finset.smul_sum, mul_smul]
  have hf : flagged (pool x (fun i ↦ c * (μ i : ℝ)))
      (pool_positive x _ (fun i ↦ mul_nonneg hc (hw i))) c =
      negMulLog c + c * flagged (pool x _) (pool_positive x _ hw) 1 := by
    simp only [flagged, entropy_roots, he]
    simpa only [flagged, entropy_roots] using flagged_scale (pool_positive x _ hw) hc
  rw [← chi_normalized, chi, dite_eq_left (fun i ↦ mul_nonneg hc (hw i)), chi,
    dite_eq_left hw, ← Finset.mul_sum, μ.normalized, mul_one, hf, negMulLog_one, sub_zero]
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

lemma chi_prior [Nonempty M] (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) :
    chi x w ≤ BinaryChannel.Feedback.uncertainty w := by
  obtain ⟨ν, hν⟩ := BinaryChannel.Feedback.posterior w hw
  have hc := Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ hw i)
  rw [hν, chi_scale _ _ hc, BinaryChannel.Feedback.uncertainty_scale]
  exact mul_le_mul_of_nonneg_left (prior_le_bound _ _) hc

end GuessTrial.OpenSpin.Holevo

end
