/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Physlib.StatisticalMechanics.ReversibleFlow
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.LindbladEvolution

/-!

# Population transport under Lindblad evolution

Directed jumps between sectors induce an exact classical master equation.

## i. Overview

For sector projections `P`, a jump from `j` to `k` lands in sector `k` and has
squared amplitude `r j k` on sector `j`. Only the multiplication rules in
`SectorJumps` are needed. The Hamiltonian preserves the sectors. Applying a fixed
real continuous linear functional to the evolved projections reads out the populations.
For a state and a complete resolution of the identity these are probabilities.
No diagonality of the initial state is required.

Under detailed balance with positive weights `q`, the population ratios obey
`ReversibleFlow.Evolves` with symmetric conductances `q i * r i j`. The entropy
statement concerns the classical populations, not the von Neumann entropy.

## ii. Key results

- `generator_sector` computes the generator on each projection.
- `population_master` gives the forward equation at every time.
- `population_reversible` and `population_entropy` give the reversible restriction.

## iii. Table of contents

- A. Sector jumps
- B. Transport of observables
- C. Detailed balance

## iv. References

The generator convention is that of the imported Lindblad evolution module.

-/

@[expose] public section

noncomputable section

open scoped ComplexOrder
open Finset

namespace PhyslibAlpha.ProbabilisticTheory.LindbladTransport

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [DecidableEq ι]


/-! ## A. Sector jumps -/

/-- Algebraic sector rules for a family of scaled partial isometries. -/
structure SectorJumps (P : ι → (H →L[ℂ] H)) (L : ι × ι → (H →L[ℂ] H)) (r : ι → ι → ℝ) : Prop where
  /-- Orthogonality and idempotence. -/
  sector : ∀ i j, P i * P j = if i = j then P i else 0
  /-- The range lies in the destination. -/
  target : ∀ i j k, P i * L (j, k) = if i = k then L (j, k) else 0
  /-- The intensity is scalar on the source and zero elsewhere. -/
  source : ∀ j k, star (L (j, k)) * L (j, k) = r j k • P j

open InnerProductSpace

omit [CompleteSpace H] in
/-- Matrix unit multiplication for an orthonormal family. -/
private lemma matrix_unit {e : ι → H} (he : Orthonormal ℂ e) (i j k l : ι) :
    rankOne ℂ (e i) (e j) * rankOne ℂ (e k) (e l) =
      if j = k then rankOne ℂ (e i) (e l) else 0 := by
  ext x
  by_cases h : j = k <;>
    simp [mul_apply_eq_comp, he.1, orthonormal_iff_ite.mp he, h]

/-- Concrete realization by jumps of amplitude `a j k` from vector `j` to vector `k`. -/
lemma rankOne_sectors {e : ι → H} (he : Orthonormal ℂ e) (a : ι → ι → ℝ) :
    SectorJumps (fun i => rankOne ℂ (e i) (e i))
      (fun b => a b.1 b.2 • rankOne ℂ (e b.2) (e b.1)) (fun j k => a j k ^ 2) := by
  constructor
  · intro i j
    by_cases h : i = j <;> simp [matrix_unit he, h]
  · intro i j k
    by_cases h : i = k <;> simp [matrix_unit he, h]
  · intro j k
    simp only [star_smul, star_trivial, ContinuousLinearMap.star_eq_adjoint,
      adjoint_rankOne, smul_mul_assoc, mul_smul_comm, matrix_unit he, ite_true,
      smul_smul, pow_two]


variable {P : ι → (H →L[ℂ] H)} {L : ι × ι → (H →L[ℂ] H)} {r : ι → ι → ℝ} [Fintype ι]

private lemma gain (h : SectorJumps P L r) (i : ι) :
    ∑ a, star (L a) * P i * L a = ∑ j, r j i • P j := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single i]
  · rw [mul_assoc, h.target, ite_eq_left rfl, h.source]
  · intro k _ hk
    rw [mul_assoc, h.target, ite_eq_right (Ne.symm hk), mul_zero]
  · simp

private lemma loss (h : SectorJumps P L r) (i : ι) :
    (2⁻¹ : ℂ) • ((∑ a, star (L a) * L a) * P i + P i * ∑ a, star (L a) * L a) =
      ∑ j, r i j • P i := by
  have hl : (∑ a, star (L a) * L a) * P i = ∑ j, r i j • P i := by
    rw [Fintype.sum_prod_type, sum_mul, sum_eq_single i]
    · simp [sum_mul, h.source, h.sector]
    · intro k _ hk
      simp [sum_mul, h.source, h.sector, hk]
    · simp
  have hr : P i * (∑ a, star (L a) * L a) = ∑ j, r i j • P i := by
    rw [Fintype.sum_prod_type, mul_sum, sum_eq_single i]
    · simp [mul_sum, h.source, h.sector]
    · intro k _ hk
      simp [mul_sum, h.source, h.sector, Ne.symm hk]
    · simp
  rw [hl, hr, ← two_smul ℂ, smul_smul]
  simp

/-! ## B. Transport of observables -/

omit [DecidableEq ι] [Fintype ι] [CompleteSpace H] in
/-- Transport the derivative at zero along an operator semigroup. -/
lemma transport (T : ℝ → (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) (A B : (H →L[ℂ] H)) (t : ℝ)
    (hadd : ∀ s, T (t + s) = T t * T s)
    (hzero : HasDerivAt (fun s => T s A) B 0)
    (ht : DifferentiableAt ℝ (fun s => T s A) t) :
    HasDerivAt (fun s => T s A) (T t B) t := by
  have h : HasDerivAt (fun s => T (t + s) A) (T t B) 0 := by
    simp only [hadd, mul_apply_eq_comp]
    exact (T t).restrictScalars ℝ |>.hasFDerivAt.comp_hasDerivAt 0 hzero
  have h' := ht.hasDerivAt
  have hh := HasDerivAt.comp_add_const 0 t (f := fun s => T s A)
    (f' := deriv (fun s => T s A) t) (by simpa using h')
  simp only [add_comm t] at h
  rw [← hh.unique h]
  exact h'

open UnitaryOneParameterGroup

variable (ℏ : ℝ) (Hm : Observable (H →L[ℂ] H))

/-- The Heisenberg generator restricts to incoming minus outgoing population flux. -/
lemma generator_sector (h : SectorJumps P L r)
    (hc : ∀ i, Commute (P i) (G ℏ Hm)) (i : ι) :
    lindbladGenerator ℏ Hm L (P i) = ∑ j, (r j i • P j - r i j • P i) := by
  rw [lindbladGenerator_apply, Ring.lie_def, (hc i).eq, sub_self, zero_add,
    lindbladDissipator_apply, gain h, loss h, sum_sub_distrib]

/-- Expectation of a sector projection in the Heisenberg picture. -/
def population (L : ι × ι → (H →L[ℂ] H)) (P : ι → (H →L[ℂ] H)) (ω : (H →L[ℂ] H) →L[ℝ] ℝ)
    (t : ℝ) (i : ι) : ℝ := ω (lindbladEvolution ℏ Hm L t (P i))

variable (ω : (H →L[ℂ] H) →L[ℝ] ℝ)

/-- Exact forward equation for the measured populations, without detailed balance. -/
lemma population_master (h : SectorJumps P L r)
    (hc : ∀ i, Commute (P i) (G ℏ Hm)) (t : ℝ) (i : ι) :
    HasDerivAt (fun s => population ℏ Hm L P ω s i)
      (∑ j, (r j i * population ℏ Hm L P ω t j - r i j * population ℏ Hm L P ω t i)) t := by
  have hz := hasDerivAt_lindbladEvolution_apply ℏ Hm L (P i) 0
  rw [lindbladEvolution_zero, one_apply_eq_self, generator_sector ℏ Hm h hc] at hz
  have ht := transport (lindbladEvolution ℏ Hm L) (P i) _ t
    (lindbladEvolution_add ℏ Hm L t) hz
    (hasDerivAt_lindbladEvolution_apply ℏ Hm L (P i) t).differentiableAt
  have hw := ω.hasFDerivAt.comp_hasDerivAt t ht
  let f := ω.comp ((lindbladEvolution ℏ Hm L t).restrictScalars ℝ)
  change HasDerivAt (fun s => population ℏ Hm L P ω s i)
    (f (∑ j, (r j i • P j - r i j • P i))) t at hw
  simp only [map_sum, map_sub, map_smul, smul_eq_mul] at hw
  exact hw

/-! ## C. Detailed balance -/

variable (q : ι → ℝ)

/-- Population divided by its reference weight. -/
def ratio (L : ι × ι → (H →L[ℂ] H)) (P : ι → (H →L[ℂ] H)) (t : ℝ) (i : ι) : ℝ :=
  population ℏ Hm L P ω t i / q i

/-- Detailed balance turns the forward equation into symmetric conductance flow. -/
lemma population_reversible (h : SectorJumps P L r)
    (hc : ∀ i, Commute (P i) (G ℏ Hm)) (hq : ∀ i, 0 < q i)
    (hb : ∀ i j, q i * r i j = q j * r j i) (t : ℝ) :
    ReversibleFlow.Evolves (fun i j => q i * r i j) q (ratio ℏ Hm ω q L P) t
      (fun i => ReversibleFlow.inflow (fun i j => q i * r i j) (ratio ℏ Hm ω q L P t) i /
        q i) := by
  intro i
  refine ⟨?_, mul_div_cancel₀ _ (hq i).ne'⟩
  unfold ReversibleFlow.inflow
  have he : ∀ j, q i * r i j * (ratio ℏ Hm ω q L P t j - ratio ℏ Hm ω q L P t i) =
      r j i * population ℏ Hm L P ω t j - r i j * population ℏ Hm L P ω t i := by
    intro j
    unfold ratio
    rw [mul_sub, hb i j]
    conv_lhs =>
      rhs
      rw [← hb i j]
    rw [mul_comm (q j), mul_comm (q i), mul_assoc, mul_div_cancel₀ _ (hq j).ne',
      mul_assoc, mul_div_cancel₀ _ (hq i).ne']
  simp only [he]
  exact (population_master ℏ Hm ω h hc t i).div_const (q i)

/-- The measured relative entropy has exactly the classical dissipation rate. -/
lemma population_entropy (h : SectorJumps P L r)
    (hc : ∀ i, Commute (P i) (G ℏ Hm)) (hq : ∀ i, 0 < q i)
    (hb : ∀ i j, q i * r i j = q j * r j i) (t : ℝ)
    (hp : ∀ i, 0 < population ℏ Hm L P ω t i) :
    HasDerivAt (fun s => ∑ i, q i * (ratio ℏ Hm ω q L P s i *
      Real.log (ratio ℏ Hm ω q L P s i)))
      (-ReversibleFlow.production (fun i j => q i * r i j) (ratio ℏ Hm ω q L P t)
        (fun i => Real.log (ratio ℏ Hm ω q L P t i))) t :=
  ReversibleFlow.hasDerivAt_entropy hb (population_reversible ℏ Hm ω q h hc hq hb t)
    (fun i => div_pos (hp i) (hq i))

/-- One active edge with unequal ratios forces strict population entropy decay. -/
lemma population_entropy_strict (h : SectorJumps P L r)
    (hc : ∀ i, Commute (P i) (G ℏ Hm)) (hq : ∀ i, 0 < q i)
    (hr : ∀ i j, 0 ≤ r i j) (hb : ∀ i j, q i * r i j = q j * r j i) (t : ℝ)
    (hp : ∀ i, 0 < population ℏ Hm L P ω t i) {i j : ι} (hij : 0 < r i j)
    (hne : ratio ℏ Hm ω q L P t i ≠ ratio ℏ Hm ω q L P t j) :
    deriv (fun s => ∑ k, q k * (ratio ℏ Hm ω q L P s k *
      Real.log (ratio ℏ Hm ω q L P s k))) t < 0 :=
  ReversibleFlow.entropy_strict hb (fun k l => mul_nonneg (hq k).le (hr k l))
    (population_reversible ℏ Hm ω q h hc hq hb t) (fun k => div_pos (hp k) (hq k))
    (i := i) (j := j) (mul_pos (hq i) hij) hne

/-- For the jumps `a i j |j⟩⟨i|`, the exact classical rates are the squared amplitudes. -/
lemma rankOne_reversible {e : ι → H} (he : Orthonormal ℂ e) (a : ι → ι → ℝ)
    (hc : ∀ i, Commute (rankOne ℂ (e i) (e i)) (G ℏ Hm)) (hq : ∀ i, 0 < q i)
    (hb : ∀ i j, q i * a i j ^ 2 = q j * a j i ^ 2) (t : ℝ) :
    let x := ratio ℏ Hm ω q (fun b => a b.1 b.2 • rankOne ℂ (e b.2) (e b.1))
      (fun i => rankOne ℂ (e i) (e i))
    let c := fun i j => q i * a i j ^ 2
    ReversibleFlow.Evolves c q x t (fun i => ReversibleFlow.inflow c (x t) i / q i) :=
  population_reversible ℏ Hm ω q (rankOne_sectors he a) hc hq hb t

end PhyslibAlpha.ProbabilisticTheory.LindbladTransport
