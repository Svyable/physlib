/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.FlaggedDensity
public import QuantumInfo.Measurements.POVM

/-!
# Measurements of a quantum memory with loss

An operational bound on information from finite measurements.

## i. Overview

A receiver applies any finite positive operator valued measure (POVM) to
the normalized state. We compute Shannon information from the Born rule,
identify it with the entropy gap after discarding the quantum output and
apply data processing. A fixed basis measurement attains equality for
every diagonal ensemble, including partial and complete recombination.

## ii. Key results

- `gain_le` bounds Shannon information by the quantum entropy gap.
- `measured_bounds` handles arbitrary incoming mass.
- `measured_diag` gives the matching measurement on diagonal memories.

## iii. Table of contents

- A. Readout of a finite ensemble
- B. A measurement attaining equality
- C. Subnormalized readout

## iv. References

The measurement and discard channel in `QuantumInfo.Measurements.POVM`.
-/

@[expose] public section

noncomputable section

namespace GuessTrial.OpenSpin.Holevo

open Matrix Real BinaryChannel.Feedback
open scoped ComplexOrder RealInnerProductSpace

/-! ## A. Readout of a finite ensemble -/

variable {D M Y : Type*} [Fintype D] [DecidableEq D] [Fintype M] [Fintype Y] [DecidableEq Y]

lemma classical_entropy (p : ProbDistribution D) : Sᵥₙ (MState.ofClassical p) = Hₛ p := by
  rw [state_entropy]
  exact diagonal_entropy (p := fun i ↦ (p i : ℝ)) (MState.ofClassical p).psd

/-- Shannon information of the measurement output about the label, in nats. -/
def gain (Λ : POVM Y D) (μ : ProbDistribution M) (x : M → MState D) : ℝ :=
  Hₛ (Λ.measure (average μ x)) - ∑ i, (μ i : ℝ) * Hₛ (Λ.measure (x i))

lemma gain_eq (Λ : POVM Y D) (μ : ProbDistribution M) (x : M → MState D) :
    gain Λ μ x = quantumGap μ (fun i ↦ Λ.measureDiscard (x i)) := by
  rw [quantumGap, ← average_channel]
  simp only [POVM.measureDiscard_apply, classical_entropy, gain]

lemma gain_le (Λ : POVM Y D) (μ : ProbDistribution M) (x : M → MState D) :
    gain Λ μ x ≤ quantumGap μ x := by
  rw [gain_eq]
  exact channel_le _ _ _

lemma gain_nonneg (Λ : POVM Y D) (μ : ProbDistribution M) (x : M → MState D) :
    0 ≤ gain Λ μ x := by
  have he : (fun y ↦ ∑ i, (μ i : ℝ) * (Λ.measure (x i) y : ℝ)) =
      fun y ↦ (Λ.measure (average μ x) y : ℝ) := by
    funext y
    change (∑ i, (μ i : ℝ) * ⟪Λ.mats y, (x i).M⟫) =
      ⟪Λ.mats y, ∑ i, (μ i : ℝ) • (x i).M⟫
    simp only [inner_sum, real_inner_smul_right]
  have h := mix_uncertainty μ (fun i ↦ Λ.measure (x i))
  rw [he, uncertainty, ProbDistribution.normalized, negMulLog_one, sub_zero] at h
  exact sub_nonneg.mpr h

/-! ## B. A measurement attaining equality -/

/-- Projective measurement in the coordinate basis, including any loss mode. -/
def basis (D : Type*) [Fintype D] [DecidableEq D] : POVM D D where
  mats i := HermitianMat.diagonal ℂ (fun j ↦ if j = i then 1 else 0)
  nonneg i := by
    rw [HermitianMat.zero_le_iff, HermitianMat.diagonal_mat, posSemidef_diagonal_iff]
    intro j
    split <;> simp
  normalized := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_finset_sum]
    apply Matrix.ext
    intro i j
    by_cases h : i = j
    · subst j
      simp [Matrix.sum_apply]
    · simp [Matrix.sum_apply, diagonal_apply_ne _ h, Matrix.one_apply, h]

lemma basis_prob (ρ : MState D) (i : D) :
    ((basis D).measure ρ i : ℝ) = (ρ.m i i).re := by
  change ⟪(basis D).mats i, ρ.M⟫ = _
  rw [HermitianMat.inner_eq_re_trace]
  simp [basis, trace, diagonal_mul, MState.m]

lemma basis_fixed (ρ : MState D) (h : ρ.m.IsDiag) : (basis D).measureDiscard ρ = ρ := by
  rw [POVM.measureDiscard_apply]
  apply MState.ext_m
  change diagonal (fun i ↦ (((basis D).measure ρ i : ℝ) : ℂ)) = ρ.m
  apply Matrix.ext
  intro i j
  by_cases hij : i = j
  · subst j
    rw [diagonal_apply_eq, basis_prob]
    exact ρ.M.H.coe_re_apply_self i
  · rw [diagonal_apply_ne _ hij, h hij]

lemma density_diag (x : Memory D) (h : x.live.IsDiag) : (density x).m.IsDiag := by
  rintro (i | ⟨⟩) (j | ⟨⟩) hij
  · exact h (fun he ↦ hij (congrArg Sum.inl he))
  · rfl
  · rfl
  · exact (hij rfl).elim

/-! ## C. Subnormalized readout -/

variable [Nonempty M]

open Classical in
/-- The receiver sees the absorbing mode as well as the live block.
A null history contributes zero independently of its chosen posterior. -/
def measured (Λ : POVM Y (D ⊕ Unit)) (x : M → Memory D) (w : M → ℝ) : ℝ :=
  if hw : ∀ i, 0 ≤ w i then
    (∑ i, w i) * gain Λ (Classical.choose (posterior w hw)) (fun i ↦ density (x i))
  else 0

lemma measured_bounds (Λ : POVM Y (D ⊕ Unit)) (x : M → Memory D) (w : M → ℝ)
    (hw : ∀ i, 0 ≤ w i) : 0 ≤ measured Λ x w ∧ measured Λ x w ≤ chi x w := by
  have hc := Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ hw i)
  rw [measured, dite_eq_left hw]
  refine ⟨mul_nonneg hc (gain_nonneg _ _ _), ?_⟩
  conv_rhs => rw [Classical.choose_spec (posterior w hw), chi_scale _ _ hc]
  exact mul_le_mul_of_nonneg_left (gain_le _ _ _) hc

lemma measured_diag (x : M → Memory D) (hx : ∀ i, (x i).live.IsDiag) (w : M → ℝ) :
    measured (basis (D ⊕ Unit)) x w = chi x w := by
  by_cases hw : ∀ i, 0 ≤ w i
  · have hc := Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ hw i)
    rw [measured, dite_eq_left hw, gain_eq]
    conv_rhs => rw [Classical.choose_spec (posterior w hw), chi_scale _ _ hc]
    have he (i : M) : (basis (D ⊕ Unit)).measureDiscard (density (x i)) = density (x i) :=
      basis_fixed _ (density_diag _ (hx i))
    simp only [he]
  · simp [measured, chi, hw]

end GuessTrial.OpenSpin.Holevo

end
