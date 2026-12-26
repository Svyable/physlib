/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.LindbladTransport
public import Physlib.StatisticalMechanics.CanonicalEnsemble.Finite

/-!

# Thermal reset by Lindblad jumps

Population errors and intersector coherences decay at the same exact rate.

## i. Overview

At rate `γ` the destination is sampled from a fixed distribution `q`, independently
of the source. Self-jumps are included. They do not affect the classical equation
but contribute to coherence loss. Detailed balance holds since the equilibrium
flux is `γ qᵢ qⱼ`. The Hamiltonian preserves the sectors. For coherences we require
a definite Hamiltonian frequency, allowing nonzero phase rotation.

## ii. Key results

- `reset_population` gives the exact population error for a normalized readout.
- `reset_coherence` gives the evolution of a coherence with its phase.
- `gibbs_relaxation` specializes both rates to the finite canonical ensemble.

## iii. Table of contents

- A. Reset jumps
- B. Exponential modes
- C. Canonical equilibrium

## iv. References

The conventions are those of the imported Lindblad and canonical ensemble modules.

-/

@[expose] public section

noncomputable section

open Finset InnerProductSpace
open scoped ComplexOrder

namespace PhyslibAlpha.ProbabilisticTheory.LindbladTransport

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {P : ι → (H →L[ℂ] H)} {L : ι × ι → (H →L[ℂ] H)} {γ : ℝ} {q : ι → ℝ}

/-! ## A. Reset jumps -/

/-- Complete orthogonal sectors with destination-dependent jump rates. -/
structure Reset (P : ι → (H →L[ℂ] H)) (L : ι × ι → (H →L[ℂ] H))
    (γ : ℝ) (q : ι → ℝ) : Prop where
  /-- Jump intensity from any sector to sector j. -/
  jumps : SectorJumps P L (fun _ j => γ * q j)
  /-- The projections are self-adjoint. -/
  hermitian : ∀ i, star (P i) = P i
  /-- The sectors exhaust the space. -/
  total : ∑ i, P i = 1
  /-- Total destination probability. -/
  mass : ∑ i, q i = 1

/-- Scaled matrix units realize the model for any finite probability distribution. -/
lemma reset_rankOne {e : ι → H} (he : Orthonormal ℂ e)
    (ht : ∑ i, rankOne ℂ (e i) (e i) = 1) (hg : 0 ≤ γ)
    (hq : ∀ i, 0 ≤ q i) (hm : ∑ i, q i = 1) :
    Reset (fun i => rankOne ℂ (e i) (e i))
      (fun b => Real.sqrt (γ * q b.2) • rankOne ℂ (e b.2) (e b.1)) γ q := by
  refine ⟨?_, ?_, ht, hm⟩
  · simpa only [Real.sq_sqrt (mul_nonneg hg (hq _))] using
      rankOne_sectors he (fun _ j => Real.sqrt (γ * q j))
  · intro i
    rw [ContinuousLinearMap.star_eq_adjoint, adjoint_rankOne]

private lemma reset_intensity (h : Reset P L γ q) :
    ∑ a, star (L a) * L a = γ • (1 : H →L[ℂ] H) := by
  rw [Fintype.sum_prod_type]
  simp only [h.jumps.source, ← sum_smul, ← mul_sum, h.mass, mul_one, ← smul_sum, h.total]

/-- A jump with a definite destination contributes no gain to a cross-sector block. -/
lemma no_gain {r : ι → ι → ℝ} (h : SectorJumps P L r) (hp : ∀ i, star (P i) = P i)
    {i j : ι} (hne : i ≠ j)
    {A : H →L[ℂ] H} (hi : P i * A = A) (hj : A * P j = A) :
    ∑ a, star (L a) * A * L a = 0 := by
  refine sum_eq_zero fun ⟨k, l⟩ _ => ?_
  by_cases hil : i = l
  · rw [mul_assoc, ← hj, mul_assoc, h.target, ite_eq_right (hne.symm.trans_eq hil),
      mul_zero, mul_zero]
  · have hz := congrArg star (h.target i k l)
    rw [ite_eq_right hil, star_mul, hp, star_zero] at hz
    rw [← hi, ← mul_assoc, hz, zero_mul, zero_mul]

/-! ## B. Exponential modes -/

open UnitaryOneParameterGroup

variable (ℏ : ℝ) (Hm : Observable (H →L[ℂ] H))

private lemma reset_diagonal (h : Reset P L γ q) (hc : ∀ i, Commute (P i) (G ℏ Hm))
    (i : ι) :
    lindbladGenerator ℏ Hm L (P i) = (γ * q i) • (1 : H →L[ℂ] H) - γ • P i := by
  rw [generator_sector ℏ Hm h.jumps hc, sum_sub_distrib, ← smul_sum, h.total,
    ← sum_smul, ← mul_sum, h.mass, mul_one]

/-- An off-diagonal block has zero gain and loses the full reset rate. -/
lemma reset_offDiagonal (h : Reset P L γ q) {i j : ι} (hne : i ≠ j)
    {A : H →L[ℂ] H} (hi : P i * A = A) (hj : A * P j = A) :
    lindbladGenerator ℏ Hm L A = A * G ℏ Hm - G ℏ Hm * A - γ • A := by
  rw [lindbladGenerator_apply, Ring.lie_def, lindbladDissipator_apply,
    no_gain h.jumps h.hermitian hne hi hj, reset_intensity h, smul_mul_assoc, mul_smul_comm, one_mul,
    mul_one, ← two_smul ℂ, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),
    one_smul, zero_sub, ← sub_eq_add_neg]

noncomputable local instance : NormedAlgebra ℚ ((H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) :=
  .restrictScalars ℚ ℂ ((H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H))

omit [DecidableEq ι] in
/-- Exponentiation of a generator eigenmode. -/
lemma evolve_mode {A : H →L[ℂ] H} {μ : ℂ}
    (h : lindbladGenerator ℏ Hm L A = μ • A) (t : ℝ) :
    lindbladEvolution ℏ Hm L t A = Complex.exp (t * μ) • A := by
  rw [Complex.exp_eq_exp_ℂ]
  refine ContinuousLinearMap.exp_apply_of_apply_eq_smul ?_
  rw [smul_apply, h, smul_smul]

/-- The centered projection is an exact eigenmode of the evolution. -/
lemma reset_centered (h : Reset P L γ q) (hc : ∀ i, Commute (P i) (G ℏ Hm))
    (i : ι) (t : ℝ) :
    lindbladEvolution ℏ Hm L t (P i - q i • (1 : H →L[ℂ] H)) =
      Real.exp (-(γ * t)) • (P i - q i • (1 : H →L[ℂ] H)) := by
  have hm : lindbladGenerator ℏ Hm L (P i - q i • (1 : H →L[ℂ] H)) =
      ((-γ : ℝ) : ℂ) • (P i - q i • (1 : H →L[ℂ] H)) := by
    rw [map_sub, ContinuousLinearMap.map_smul_of_tower, lindbladGenerator_one,
      smul_zero, sub_zero, reset_diagonal ℏ Hm h hc, Complex.coe_smul, neg_smul,
      smul_sub, smul_smul, neg_sub]
  rw [evolve_mode ℏ Hm hm, ← Complex.coe_smul (Real.exp _), Complex.ofReal_exp,
    mul_comm γ t, ← mul_neg, Complex.ofReal_mul]

/-- A normalized linear readout relaxes exactly, independently of initial coherences. -/
lemma reset_population (h : Reset P L γ q) (hc : ∀ i, Commute (P i) (G ℏ Hm))
    (ω : (H →L[ℂ] H) →L[ℝ] ℝ) (hw : ω 1 = 1) (i : ι) (t : ℝ) :
    population ℏ Hm L P ω t i - q i = Real.exp (-(γ * t)) * (ω (P i) - q i) := by
  have ha := reset_centered ℏ Hm h hc i t
  rw [map_sub, ContinuousLinearMap.map_smul_of_tower, lindbladEvolution_apply_one] at ha
  simpa only [population, map_sub, map_smul, hw, smul_eq_mul, mul_one] using congrArg ω ha

/-- The Hamiltonian frequency survives the reset as a phase. -/
lemma reset_coherence (h : Reset P L γ q) {i j : ι} (hne : i ≠ j)
    {A : H →L[ℂ] H} (hi : P i * A = A) (hj : A * P j = A) {ν : ℝ}
    (hν : A * G ℏ Hm - G ℏ Hm * A = (ν * Complex.I) • A) (t : ℝ) :
    lindbladEvolution ℏ Hm L t A =
      Complex.exp (t * (ν * Complex.I - γ)) • A := by
  apply evolve_mode
  rw [reset_offDiagonal ℏ Hm h hne hi hj, hν, sub_smul, Complex.coe_smul]

/-- The coherence norm decays at exactly the population rate. -/
lemma reset_coherence_norm (h : Reset P L γ q) {i j : ι} (hne : i ≠ j)
    {A : H →L[ℂ] H} (hi : P i * A = A) (hj : A * P j = A) {ν : ℝ}
    (hν : A * G ℏ Hm - G ℏ Hm * A = (ν * Complex.I) • A) (t : ℝ) :
    ‖lindbladEvolution ℏ Hm L t A‖ = Real.exp (-(γ * t)) * ‖A‖ := by
  rw [reset_coherence ℏ Hm h hne hi hj hν, norm_smul, Complex.norm_exp]
  simp [mul_comm γ t]

open Filter Topology

/-- Positive reset rates give pointwise convergence for every sector. -/
lemma reset_tendsto (h : Reset P L γ q) (hc : ∀ i, Commute (P i) (G ℏ Hm))
    (ω : (H →L[ℂ] H) →L[ℝ] ℝ) (hw : ω 1 = 1) (hg : 0 < γ) (i : ι) :
    Tendsto (fun t => population ℏ Hm L P ω t i) atTop (𝓝 (q i)) := by
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hg)
  have hr := (he.mul_const (ω (P i) - q i)).add_const (q i)
  rw [zero_mul, zero_add] at hr
  exact hr.congr fun t => (sub_eq_iff_eq_add.mp (reset_population ℏ Hm h hc ω hw i t)).symm

/-! ## C. Canonical equilibrium -/

/-- A Hamiltonian eigenvector determines a reducing rank-one projection. -/
lemma energy_sector {B : H →L[ℂ] H} (hb : star B = B)
    {x : H} {E : ℝ} (hx : B x = (E : ℂ) • x) :
    let D := rankOne ℂ x x
    B * D = (E : ℂ) • D ∧ D * B = (E : ℂ) • D := by
  have h : B * rankOne ℂ x x = (E : ℂ) • rankOne ℂ x x := by
    ext y
    simp [mul_apply_eq_comp, hx]
    exact smul_comm _ _ _
  refine ⟨h, ?_⟩
  have hh := congrArg star h
  rw [star_mul, hb, star_smul, ContinuousLinearMap.star_eq_adjoint, adjoint_rankOne] at hh
  simpa using hh

/-- The commutator frequency of a block is the energy difference divided by ℏ. -/
lemma energy_frequency {B : H →L[ℂ] H} (hb : star B = B)
    {x y : H} {Ex Ey : ℝ} (hx : B x = (Ex : ℂ) • x) (hy : B y = (Ey : ℂ) • y)
    {A : H →L[ℂ] H} (hi : rankOne ℂ x x * A = A) (hj : A * rankOne ℂ y y = A)
    (b : ℝ) :
    A * ((Complex.I / b) • B) - ((Complex.I / b) • B) * A =
      (((Ey - Ex) / b : ℝ) * Complex.I) • A := by
  have hl : B * A = (Ex : ℂ) • A := by
    calc
      _ = B * (rankOne ℂ x x * A) := by rw [hi]
      _ = _ := by rw [← mul_assoc, (energy_sector hb hx).1, smul_mul_assoc, hi]
  have hr : A * B = (Ey : ℂ) • A := by
    calc
      _ = A * rankOne ℂ y y * B := by rw [hj]
      _ = _ := by rw [mul_assoc, (energy_sector hb hy).2, mul_smul_comm, hj]
  rw [mul_smul_comm, smul_mul_assoc, hl, hr, smul_smul, smul_smul, ← sub_smul,
    Complex.ofReal_div, Complex.ofReal_sub]
  congr 1
  ring

open Temperature
open scoped Temperature CanonicalEnsemble

variable {κ : Type} [Fintype κ] [DecidableEq κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] [Nonempty κ]

/-- Simultaneous Gibbs relaxation for the same jump family, including self-jumps.
The readout is normalized. The target weights are those of the supplied ensemble. -/
lemma gibbs_relaxation (kB : BoltzmannConstant) (C : CanonicalEnsemble κ) [C.IsFinite]
    (T : Temperature) {e : κ → H} (he : Orthonormal ℂ e)
    (ht : ∑ k, rankOne ℂ (e k) (e k) = 1) (hg : 0 < γ)
    (hE : ∀ k, (Hm : H →L[ℂ] H) (e k) = (C.energy k : ℂ) • e k)
    (ω : (H →L[ℂ] H) →L[ℝ] ℝ) (hw : ω 1 = 1) {i j : κ} (hne : i ≠ j) :
    let A := rankOne ℂ (e i) (e j)
    let π := C.probability kB T
    let D := fun k => rankOne ℂ (e k) (e k)
    let J := fun b : κ × κ => Real.sqrt (γ * π b.2) • rankOne ℂ (e b.2) (e b.1)
    (∀ k t, population ℏ Hm J D ω t k - π k = Real.exp (-(γ * t)) * (ω (D k) - π k)) ∧
    (∀ t, ‖lindbladEvolution ℏ Hm J t A‖ = Real.exp (-(γ * t)) * ‖A‖) ∧
    (∀ k, Tendsto (fun t => population ℏ Hm J D ω t k) atTop (𝓝 (π k))) := by
  have hr := reset_rankOne he ht hg.le (C.probability_nonneg_finite kB T)
    (C.sum_probability_eq_one kB T)
  have hc : ∀ k, Commute (rankOne ℂ (e k) (e k)) (G ℏ Hm) := by
    intro k
    have hk := energy_sector Hm.2.star_eq (hE k)
    show _ * _ = _ * _
    rw [G, mul_smul_comm, smul_mul_assoc, hk.1, hk.2]
  have hi : rankOne ℂ (e i) (e i) * rankOne ℂ (e i) (e j) = rankOne ℂ (e i) (e j) := by
    ext x
    simp [mul_apply_eq_comp, he.1]
  have hj : rankOne ℂ (e i) (e j) * rankOne ℂ (e j) (e j) = rankOne ℂ (e i) (e j) := by
    ext x
    simp [mul_apply_eq_comp, he.1]
  have hν := energy_frequency Hm.2.star_eq (hE i) (hE j) hi hj ℏ
  exact ⟨reset_population ℏ Hm hr hc ω hw, reset_coherence_norm ℏ Hm hr hne hi hj hν,
    reset_tendsto ℏ Hm hr hc ω hw hg⟩

end PhyslibAlpha.ProbabilisticTheory.LindbladTransport
