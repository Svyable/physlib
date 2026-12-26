/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.StatisticalMechanics.AttainedGap
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.LindbladNetwork

/-!
# Exact centered spectrum of rank-one jump dynamics

The slowest nonconstant mode is either a diagonal eigenfunction or one matrix unit.

## i. Overview

A complete orthonormal energy basis gives coordinates on the entire complex
operator space. The diagonal evolves by the backward Markov generator and each
off-diagonal coordinate by a complex scalar. The gap is the minimum of minus
the real part on nonzero eigenoperators of zero stationary expectation.
This convention assigns gap zero to a disconnected classical network.

## ii. Key results

- `matrix_expansion` and `generator_coordinates` describe every operator.
- `exact_quantum_gap` supplies both extremizers and the sharp minimum.

## iii. Table of contents

- A. Operator coordinates
- B. Block decomposition
- C. Sharp rates
- D. Rank-one Lindblad jumps

## iv. References

The signs and rate conventions follow the imported Lindblad transport modules.

-/

@[expose] public section
noncomputable section

open Finset InnerProductSpace ReversibleFlow
open scoped ComplexOrder

namespace PhyslibAlpha.ProbabilisticTheory.LindbladTransport

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι : Type*} {e : ι → H}

/-! ## A. Operator coordinates -/

/-- Matrix coefficient as a complex linear functional. -/
def entry (e : ι → H) (i j : ι) : (H →L[ℂ] H) →ₗ[ℂ] ℂ where
  toFun A := inner ℂ (e i) (A (e j))
  map_add' A B := by simp [inner_add_right]
  map_smul' a A := by simp [inner_smul_right]

variable [Fintype ι]

/-- Reconstruct an arbitrary bounded operator from its matrix coefficients. -/
lemma matrix_expansion (ht : ∑ i, rankOne ℂ (e i) (e i) = 1) (A : H →L[ℂ] H) :
    A = ∑ i, ∑ j, entry e i j A • rankOne ℂ (e i) (e j) := by
  calc
    A = (∑ i, rankOne ℂ (e i) (e i)) * A * (∑ i, rankOne ℂ (e i) (e i)) := by
      rw [ht, one_mul, mul_one]
    _ = _ := by
      rw [sum_mul, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      ext x
      simp [entry, mul_apply_eq_comp, smul_comm (inner ℂ (e j) x)]

variable [DecidableEq ι]

omit [Fintype ι] in
lemma entry_unit (he : Orthonormal ℂ e) (i j k l : ι) :
    entry e i j (rankOne ℂ (e k) (e l)) =
      if i = k then (if j = l then (1 : ℂ) else 0) else 0 := by
  change inner ℂ (e i) (rankOne ℂ (e k) (e l) (e j)) = _
  rw [rankOne_apply, inner_smul_right, orthonormal_iff_ite.mp he, orthonormal_iff_ite.mp he]
  by_cases hi : i = k <;> by_cases hj : j = l <;> simp [hi, hj, eq_comm (a := l)]

/-- Every complex coefficient array occurs, and its operator is unique. -/
def operatorCoordinates (he : Orthonormal ℂ e)
    (ht : ∑ i, rankOne ℂ (e i) (e i) = 1) :
    (H →L[ℂ] H) ≃ₗ[ℂ] (ι → ι → ℂ) where
  toFun A i j := entry e i j A
  invFun M := ∑ i, ∑ j, M i j • rankOne ℂ (e i) (e j)
  map_add' A B := by ext i j; simp
  map_smul' a A := by ext i j; simp
  left_inv A := (matrix_expansion ht A).symm
  right_inv M := by
    funext i j
    dsimp only
    rw [sum_comm]
    simp only [map_sum, map_smul, smul_eq_mul, entry_unit he, mul_ite, mul_zero, mul_one,
      sum_ite_eq, mem_univ, ite_true]

/-- Diagonal observable in the energy basis. -/
def diagonalOp (e : ι → H) (x : ι → ℂ) : H →L[ℂ] H :=
  ∑ i, x i • rankOne ℂ (e i) (e i)

lemma entry_diagonal (he : Orthonormal ℂ e) (x : ι → ℂ) (i j : ι) :
    entry e i j (diagonalOp e x) = if j = i then x i else 0 := by
  simp [diagonalOp, map_sum, entry_unit he, mul_ite]

/-! ## B. Block decomposition -/

variable {K : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)} {r : ι → ι → ℝ}
variable {ν : ι → ι → ℝ}

/-- The scalar on an off-diagonal matrix unit. -/
def frequencyMode (r ν : ι → ι → ℝ) (i j : ι) : ℂ :=
  ν i j * Complex.I - damping r i j

/-- Action on the generating matrix units. -/
structure UnitAction (e : ι → H) (r ν : ι → ι → ℝ)
    (K : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) : Prop where
  /-- Action on sector observations. -/
  diag : ∀ i, K (rankOne ℂ (e i) (e i)) =
    ∑ j, (r j i • rankOne ℂ (e j) (e j) - r i j • rankOne ℂ (e i) (e i))
  /-- Action on coherences. -/
  cross : ∀ i j, i ≠ j → K (rankOne ℂ (e i) (e j)) =
    frequencyMode r ν i j • rankOne ℂ (e i) (e j)

private lemma diagonal_action (he : Orthonormal ℂ e) (h : UnitAction e r ν K)
    (x : ι → ℂ) (i j : ι) :
    entry e i j (K (diagonalOp e x)) = if j = i then backward r x i else 0 := by
  have ha (k : ι) : entry e i j (K (rankOne ℂ (e k) (e k))) =
      (if j = i then (r i k : ℂ) else 0) -
      (if i = k then (if j = k then ∑ l, (r k l : ℂ) else 0) else 0) := by
    rw [h.diag, sum_sub_distrib, ← sum_smul, map_sub]
    simp only [map_sum, ← Complex.coe_smul, map_smul, entry_unit he, smul_eq_mul, mul_ite,
      mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true, Complex.ofReal_sum]
  unfold diagonalOp
  simp only [map_sum, map_smul, ha, smul_eq_mul, mul_sub, sum_sub_distrib, mul_ite,
    mul_zero, sum_ite_eq, mem_univ, ite_true]
  by_cases hj : j = i
  · simp [hj, backward, mul_sub, sum_sub_distrib, mul_sum, mul_comm]
  · simp [hj]

private lemma split_action (ht : ∑ i, rankOne ℂ (e i) (e i) = 1)
    (h : UnitAction e r ν K) (A : H →L[ℂ] H) :
    K A = K (diagonalOp e (fun k => entry e k k A)) +
      ∑ i, ∑ j, (if j = i then 0 else frequencyMode r ν i j * entry e i j A) •
        rankOne ℂ (e i) (e j) := by
  conv_lhs => rw [matrix_expansion ht A]
  unfold diagonalOp
  rw [map_sum, map_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [map_sum]
  have hs := sum_ite_eq univ i (fun j => K (entry e i j A • rankOne ℂ (e i) (e j)))
  rw [ite_eq_left (mem_univ i)] at hs
  conv_rhs => lhs; rw [← hs]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij, Ne.symm hij, h.cross i j hij, smul_smul, mul_comm]

/-- All coordinates, including mixed operators, split into the backward generator
and independent one-dimensional coherence blocks. -/
lemma generator_coordinates (he : Orthonormal ℂ e)
    (ht : ∑ i, rankOne ℂ (e i) (e i) = 1) (h : UnitAction e r ν K)
    (A : H →L[ℂ] H) (i j : ι) :
    entry e i j (K A) =
      if j = i then backward r (fun k => entry e k k A) i
      else frequencyMode r ν i j * entry e i j A := by
  rw [split_action ht h A, map_add, diagonal_action he h]
  rw [sum_comm (s := univ) (t := univ)]
  simp only [map_sum, map_smul, smul_eq_mul, entry_unit he, mul_ite, mul_zero, mul_one,
    sum_ite_eq, mem_univ, ite_true]
  split <;> simp

omit [DecidableEq ι] in
private lemma ext_entry (ht : ∑ i, rankOne ℂ (e i) (e i) = 1)
    {A B : H →L[ℂ] H} (h : ∀ i j, entry e i j A = entry e i j B) : A = B := by
  calc
    A = _ := matrix_expansion ht A
    _ = B := by simp_rw [h]; exact (matrix_expansion ht B).symm

/-! ## C. Sharp rates -/

/-- Rates on the centered space. A centered stationary operator contributes zero. -/
def modeRates (e : ι → H) (q : ι → ℝ)
    (K : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) : Set ℝ :=
  {a | ∃ (A : H →L[ℂ] H) (μ : ℂ), A ≠ 0 ∧ (∑ i, (q i : ℂ) * entry e i i A) = 0 ∧
    K A = μ • A ∧ a = -μ.re}

variable {q : ι → ℝ} {g : ℝ}

/-- Every ordered pair contributes its exact damping rate. -/
lemma coherence_attained (he : Orthonormal ℂ e) (h : UnitAction e r ν K)
    (q : ι → ℝ) {i j : ι} (hne : i ≠ j) : damping r i j ∈ modeRates e q K := by
  refine ⟨rankOne ℂ (e i) (e j), frequencyMode r ν i j, ?_, ?_, h.cross i j hne, ?_⟩
  · intro hz
    have ha := entry_unit he i j i j
    simp [hz] at ha
  · refine sum_eq_zero fun k _ => ?_
    by_cases hk : k = i <;> simp [entry_unit he, hk, hne]
  · simp [frequencyMode]

/-- Lift a real minimizing mode to a nonzero diagonal eigenoperator. -/
lemma diagonal_attained (he : Orthonormal ℂ e) (ht : ∑ i, rankOne ℂ (e i) (e i) = 1)
    (h : UnitAction e r ν K) (hg : SharpGap q r g) : g ∈ modeRates e q K := by
  obtain ⟨x, hm, hu, hx⟩ := hg.mode
  let z := fun i => (x i : ℂ)
  refine ⟨diagonalOp e z, -(g : ℂ), ?_, ?_, ?_, by simp⟩
  · intro hz
    have hx0 (i : ι) : x i = 0 := by
      have ha := entry_diagonal he z i i
      simpa [hz, z] using ha.symm
    simp [quadratic, hx0] at hu
  · simp only [entry_diagonal he, ite_true, z]
    exact_mod_cast hm
  · apply ext_entry ht
    intro i j
    rw [diagonal_action he h, map_smul, entry_diagonal he, smul_eq_mul]
    split
    · unfold backward z
      exact_mod_cast hx i
    · simp

/-- A mixed eigenoperator cannot hide a slower rate. Any nonzero coherence
pins its eigenvalue. A purely diagonal mode obeys the classical gap inequality. -/
lemma rate_cases (he : Orthonormal ℂ e) (ht : ∑ i, rankOne ℂ (e i) (e i) = 1)
    (h : UnitAction e r ν K) (hq : ∀ i, 0 < q i)
    (hb : ∀ i j, q i * r i j = q j * r j i) (hg : SharpGap q r g)
    {a : ℝ} (ha : a ∈ modeRates e q K) :
    g ≤ a ∨ ∃ i j, i ≠ j ∧ a = damping r i j := by
  obtain ⟨A, μ, hn, hm, hA, rfl⟩ := ha
  have hc := generator_coordinates he ht h A
  by_cases ho : ∃ i j, i ≠ j ∧ entry e i j A ≠ 0
  · obtain ⟨i,j,hij,hij'⟩ := ho
    have hμ := hc i j
    rw [hA, map_smul, smul_eq_mul, ite_eq_right (Ne.symm hij)] at hμ
    exact Or.inr ⟨i, j, hij, by simp [mul_right_cancel₀ hij' hμ, frequencyMode]⟩
  left
  let z := fun i => entry e i i A
  have hz : z ≠ 0 := by
    intro h0
    apply hn
    apply ext_entry ht
    intro i j
    rw [map_zero]
    by_cases hij : i = j
    · subst j
      exact congrFun h0 i
    · exact Classical.byContradiction fun hh => ho ⟨i, j, hij, hh⟩
  apply complex_mode_bound hq hb hg.lower hz hm
  intro i
  have hd := hc i i
  rw [hA, map_smul, smul_eq_mul, ite_eq_left rfl] at hd
  exact hd.symm

/-- The minimum of both blocks is attained, including when they tie. -/
lemma block_minimum (he : Orthonormal ℂ e) (ht : ∑ i, rankOne ℂ (e i) (e i) = 1)
    (h : UnitAction e r ν K) (hq : ∀ i, 0 < q i)
    (hb : ∀ i j, q i * r i j = q j * r j i) (hg : SharpGap q r g)
    {i j : ι} (hne : i ≠ j) (hd : ∀ k l, k ≠ l → damping r i j ≤ damping r k l) :
    IsLeast (modeRates e q K) (min g (damping r i j)) := by
  constructor
  · rcases le_total g (damping r i j) with hle | hle
    · rw [min_eq_left hle]
      exact diagonal_attained he ht h hg
    · rw [min_eq_right hle]
      exact coherence_attained he h q hne
  · intro a ha
    rcases rate_cases he ht h hq hb hg ha with hga | ⟨k,l,hkl,rfl⟩
    · exact (min_le_left _ _).trans hga
    · exact (min_le_right _ _).trans (hd k l hkl)

omit [DecidableEq ι] in
private lemma least_pair [Nontrivial ι] (r : ι → ι → ℝ) :
    ∃ i j, i ≠ j ∧ ∀ k l, k ≠ l → damping r i j ≤ damping r k l := by
  classical
  obtain ⟨u,v,huv⟩ := exists_pair_ne ι
  let s := univ.filter (fun p : ι × ι => p.1 ≠ p.2)
  obtain ⟨⟨i,j⟩,hm,hd⟩ := exists_min_image s (fun p => damping r p.1 p.2)
    ⟨(u,v), mem_filter.mpr ⟨mem_univ _, huv⟩⟩
  exact ⟨i, j, (mem_filter.mp hm).2, fun k l hkl => hd (k,l) (mem_filter.mpr ⟨mem_univ _, hkl⟩)⟩

/-! ## D. Rank-one Lindblad jumps -/

open UnitaryOneParameterGroup

variable [CompleteSpace H] (ℏ : ℝ) (Hm : Observable (H →L[ℂ] H)) {E : ι → ℝ}

/-- One jump per ordered pair, with the square root of the transition rate. -/
def transition (e : ι → H) (r : ι → ι → ℝ) (p : ι × ι) : H →L[ℂ] H :=
  Real.sqrt (r p.1 p.2) • rankOne ℂ (e p.2) (e p.1)

/-- Direct computation of both blocks for the actual Lindblad generator. -/
lemma rankOne_action (he : Orthonormal ℂ e) (hr : ∀ i j, 0 ≤ r i j)
    (hE : ∀ i, (Hm : H →L[ℂ] H) (e i) = (E i : ℂ) • e i) :
    UnitAction e r (fun i j => (E j - E i) / ℏ)
      (lindbladGenerator ℏ Hm (transition e r)) := by
  have hs : SectorJumps (fun i => rankOne ℂ (e i) (e i)) (transition e r) r := by
    have h := rankOne_sectors he (fun i j => Real.sqrt (r i j))
    simp only [Real.sq_sqrt (hr _ _)] at h
    exact h
  have hc : ∀ i, Commute (rankOne ℂ (e i) (e i)) (G ℏ Hm) := by
    intro i
    have hi := energy_sector Hm.2.star_eq (hE i)
    show _ * _ = _ * _
    rw [G, mul_smul_comm, smul_mul_assoc, hi.1, hi.2]
  refine ⟨generator_sector ℏ Hm hs hc, ?_⟩
  intro i j hij
  have hi : rankOne ℂ (e i) (e i) * rankOne ℂ (e i) (e j) = rankOne ℂ (e i) (e j) := by
    ext x
    simp [mul_apply_eq_comp, he.1]
  have hj : rankOne ℂ (e i) (e j) * rankOne ℂ (e j) (e j) = rankOne ℂ (e i) (e j) := by
    ext x
    simp [mul_apply_eq_comp, he.1]
  have hp (k : ι) : star (rankOne ℂ (e k) (e k)) = rankOne ℂ (e k) (e k) := by
    rw [ContinuousLinearMap.star_eq_adjoint, adjoint_rankOne]
  rw [network_generator ℏ Hm hs hp hij hi hj, G,
    energy_frequency Hm.2.star_eq (hE i) (hE j) hi hj ℏ, frequencyMode, sub_smul,
    Complex.coe_smul]

/-- Exact gap for finite rank-one reversible jumps. The minimum is attained by
a centered diagonal operator or a slowest matrix unit. Both witnesses exist
independently of which rate is smaller. -/
lemma exact_quantum_gap [Nontrivial ι] (he : Orthonormal ℂ e)
    (ht : ∑ i, rankOne ℂ (e i) (e i) = 1)
    (hE : ∀ i, (Hm : H →L[ℂ] H) (e i) = (E i : ℂ) • e i)
    (hr : ∀ i j, 0 ≤ r i j) (hq : ∀ i, 0 < q i)
    (hm : ∑ i, q i = 1)
    (hb : ∀ i j, q i * r i j = q j * r j i) :
    let K := lindbladGenerator ℏ Hm (transition e r)
    ∃ (g : ℝ) (i j : ι), SharpGap q r g ∧
      IsGreatest {b | Gap (fun k l => q k * r k l) q b} g ∧
      i ≠ j ∧ (∀ k l, k ≠ l → damping r i j ≤ damping r k l) ∧
      g ∈ modeRates e q K ∧ damping r i j ∈ modeRates e q K ∧
      IsLeast (modeRates e q K) (min g (damping r i j)) := by
  obtain ⟨g,hg⟩ := exists_sharp_gap hq hm hb
  obtain ⟨i,j,hij,hd⟩ := least_pair r
  have h := rankOne_action ℏ Hm he hr hE
  exact ⟨g, i, j, hg, hg.greatest hb, hij, hd, diagonal_attained he ht h hg,
    coherence_attained he h q hij, block_minimum he ht h hq hb hg hij hd⟩

end PhyslibAlpha.ProbabilisticTheory.LindbladTransport
