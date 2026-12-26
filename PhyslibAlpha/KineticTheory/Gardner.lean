/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Gardner available energy in a finite plasma

Reversible rearrangement bounds the particle energy released by diffusive exchanges.

## i. Overview

Divide phase space into equal volumes. Cell `i` has single particle energy `E i` and
population `f i`. Physical populations are nonnegative, although the algebra works for
all real values. A reversible placement moves the contents of each cell to a distinct
destination. A diffusive exchange averages two populations without changing their sum.

At any placement, the energy after averaging is the mean of two placement energies.
Both are bounded below by the original ground energy. Their difference gives a quantitative
loss if the energy levels are separated. The bound concerns particle energy only. It makes
no assertion that a given rearrangement is dynamically accessible or yields useful work.

## ii. Key results

- `availableEnergy_eq_zero_iff` characterizes the ground states, including ties.
- `release_add_loss_le_availableEnergy` bounds the release after any finite sequence of
  exchanges and a final reversible placement, charging every exchange.
- `release_mul_le_availableEnergy_mul` gives a uniform bound using only the
  energy spacing and diameter. A two-cell inversion attains the factor one half.

## iii. Table of contents

- A. Reversible placements
- B. Diffusive exchanges
- C. A uniform bound for pure diffusion

## iv. References

* E. J. Kolmes and N. J. Fisch, Recovering Gardner Restacking with Purely Diffusive
  Operations, [arXiv:2009.03882](https://arxiv.org/abs/2009.03882). The paper describes
  the exchange and averaging operations. Here the discretization stays fixed.
  [ref: kolmes_fisch_2020_restacking]
-/

@[expose] public section

namespace KineticTheory.Gardner

open Equiv Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (E f : ι → ℝ)

/-!

## A. Reversible placements

-/

/-- Total particle energy, with the common cell volume absorbed in the populations. -/
noncomputable def energy : ℝ := ∑ i, f i * E i

/-- Least energy under reversible restacking. A placement sends population i to cell σ i. -/
noncomputable def groundEnergy : ℝ :=
  univ.inf' univ_nonempty fun σ : Perm ι => energy (E ∘ σ) f

/-- Energy that can be released by rearranging the cell populations. -/
noncomputable def availableEnergy : ℝ := energy E f - groundEnergy E f

lemma groundEnergy_le (σ : Perm ι) : groundEnergy E f ≤ energy (E ∘ σ) f :=
  inf'_le (fun τ : Perm ι => energy (E ∘ τ) f) (mem_univ σ)

lemma exists_groundEnergy : ∃ σ : Perm ι, groundEnergy E f = energy (E ∘ σ) f := by
  obtain ⟨σ, _, hσ⟩ := exists_mem_eq_inf' univ_nonempty
    (fun τ : Perm ι => energy (E ∘ τ) f)
  exact ⟨σ, hσ⟩

lemma availableEnergy_nonneg : 0 ≤ availableEnergy E f :=
  sub_nonneg.mpr (groundEnergy_le E f 1)

/-- Exact signed energy released by exchanging two cells. -/
lemma energy_sub_swap (i j : ι) :
    energy E f - energy (E ∘ swap i j) f = (f i - f j) * (E i - E j) := by
  by_cases hij : i = j
  · subst j
    simp
  unfold energy
  rw [← sum_sub_distrib]
  have h : ({i, j} : Finset ι) ⊆ univ := subset_univ _
  rw [← sum_subset h, sum_pair hij]
  · simp only [Function.comp_apply, swap_apply_left, swap_apply_right]
    ring
  · intro k _ hk
    simp only [mem_insert, mem_singleton, not_or] at hk
    simp [swap_apply_of_ne_of_ne hk.1 hk.2]

/-- The ground states are precisely the populations with no strict inversion.
Equal energies need not have equal populations. -/
lemma availableEnergy_eq_zero_iff :
    availableEnergy E f = 0 ↔ ∀ i j, E i < E j → f j ≤ f i := by
  constructor
  · intro h i j hE
    by_contra! hf
    have hpos := mul_pos (sub_pos.mpr hf) (sub_pos.mpr hE)
    rw [← energy_sub_swap E f j i] at hpos
    exact (not_lt_of_ge ((sub_eq_zero.mp h).trans_le
      (groundEnergy_le E f (swap j i)))) (sub_pos.mp hpos)
  · intro h
    obtain ⟨σ, hσ⟩ := exists_groundEnergy E f
    have ha : Antivary f E := fun {i j} => h i j
    exact sub_eq_zero.mpr (le_antisymm (hσ.symm ▸
      (show energy E f ≤ energy (E ∘ σ) f from ha.sum_mul_le_sum_mul_comp_perm))
      (groundEnergy_le E f 1))

/-!

## B. Diffusive exchanges

-/

/-- One diffusive exchange replaces both populations by their arithmetic mean. -/
noncomputable def mix (i j : ι) (k : ι) : ℝ := (f k + f (swap i j k)) / 2

lemma energy_mix (i j : ι) :
    energy E (mix f i j) = (energy E f + energy (E ∘ swap i j) f) / 2 := by
  have h := Equiv.sum_comp (swap i j) (fun k => f k * E (swap i j k))
  simp only [swap_apply_self] at h
  unfold energy mix
  simp only [Function.comp_apply, div_eq_mul_inv, mul_right_comm _ (2 : ℝ)⁻¹,
    add_mul, sum_add_distrib, ← sum_mul, h]

/-- The loss of recoverable energy from one averaging step. The spacing assumption
can be used with zero when distinct cells share an energy level. -/
lemma groundEnergy_add_le_mix (i j : ι) (d : ℝ)
    (hd : ∀ a b, a ≠ b → d ≤ |E a - E b|) :
    groundEnergy E f + |f i - f j| * d / 2 ≤ groundEnergy E (mix f i j) := by
  by_cases hij : i = j
  · subst j
    have h : mix f i i = f := by
      ext k
      simp [mix, add_self_div_two]
    simp [h]
  obtain ⟨σ, hσ⟩ := exists_groundEnergy E (mix f i j)
  rw [hσ, energy_mix]
  have h₁ := groundEnergy_le E f σ
  have h₂ : groundEnergy E f ≤ energy ((E ∘ σ) ∘ swap i j) f :=
    groundEnergy_le E f (σ * swap i j)
  have hgap : |f i - f j| * d ≤
      |energy (E ∘ σ) f - energy ((E ∘ σ) ∘ swap i j) f| := by
    rw [energy_sub_swap, abs_mul]
    exact mul_le_mul_of_nonneg_left (hd _ _ (σ.injective.ne hij)) (abs_nonneg _)
  rcases le_total (energy (E ∘ σ) f) (energy ((E ∘ σ) ∘ swap i j) f) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hgap
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hgap
    linarith

/-- Apply a finite list of diffusive exchanges in chronological order. -/
noncomputable def diffuse (steps : List (ι × ι)) : ι → ℝ :=
  steps.foldl (fun g p => mix g p.1 p.2) f

/-- Total population transferred, counting each exchange at the populations just before it. -/
noncomputable def transferred (f : ι → ℝ) : List (ι × ι) → ℝ
  | [] => 0
  | (i, j) :: steps => |f i - f j| / 2 + transferred (mix f i j) steps

/-- Each exchange raises the least accessible energy by at least the minimum level
spacing times the population moved. These losses accumulate along the entire path. -/
lemma groundEnergy_add_le_diffuse (steps : List (ι × ι)) (d : ℝ)
    (hd : ∀ a b, a ≠ b → d ≤ |E a - E b|) :
    groundEnergy E f + transferred f steps * d ≤ groundEnergy E (diffuse f steps) := by
  induction steps generalizing f with
  | nil => simp [transferred, diffuse]
  | cons p steps ih =>
    obtain ⟨i, j⟩ := p
    rw [transferred]
    change _ ≤ groundEnergy E (diffuse (mix f i j) steps)
    exact le_trans (by linarith [groundEnergy_add_le_mix E f i j d hd]) (ih (mix f i j))

/-- Even allowing an optimal reversible placement after diffusion, the energy released
plus the accumulated loss cannot exceed the initial Gardner available energy. -/
lemma release_add_loss_le_availableEnergy (steps : List (ι × ι)) (σ : Perm ι)
    (d : ℝ) (hd : ∀ a b, a ≠ b → d ≤ |E a - E b|) :
    energy E f - energy (E ∘ σ) (diffuse f steps) + transferred f steps * d ≤
      availableEnergy E f := by
  unfold availableEnergy
  linarith [(groundEnergy_add_le_diffuse E f steps d hd).trans (groundEnergy_le E _ σ)]

/-!

## C. A uniform bound for pure diffusion

-/

/-- The energy released by a diffusive path is bounded by the population moved
times an upper bound on the energy differences. Energy increases are allowed. -/
lemma release_le_transferred_mul (steps : List (ι × ι)) (D : ℝ)
    (hD : ∀ a b, |E a - E b| ≤ D) :
    energy E f - energy E (diffuse f steps) ≤ transferred f steps * D := by
  induction steps generalizing f with
  | nil => simp [diffuse, transferred]
  | cons p steps ih =>
    obtain ⟨i, j⟩ := p
    rw [transferred]
    change energy E f - energy E (diffuse (mix f i j) steps) ≤ _
    have h : energy E f - energy (E ∘ swap i j) f ≤ |f i - f j| * D := by
      rw [energy_sub_swap]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hD i j) (abs_nonneg _)
    linarith [ih (mix f i j), energy_mix E f i j]

/-- On a fixed grid with positive minimum spacing d and diameter D, pure diffusion
releases at most D / (D + d) of the Gardner available energy. The product form also
covers degenerate levels. No reversible placement is allowed after diffusion here. -/
lemma release_mul_le_availableEnergy_mul (steps : List (ι × ι)) {d D : ℝ}
    (hd₀ : 0 ≤ d) (hd : ∀ a b, a ≠ b → d ≤ |E a - E b|)
    (hD : ∀ a b, |E a - E b| ≤ D) :
    (energy E f - energy E (diffuse f steps)) * (D + d) ≤ availableEnergy E f * D := by
  by_cases h : Nonempty ι
  · obtain ⟨i⟩ := h
    have hD₀ := (abs_nonneg _).trans (hD i i)
    have h₁ : energy E f - energy E (diffuse f steps) + transferred f steps * d ≤
        availableEnergy E f := release_add_loss_le_availableEnergy E f steps 1 d hd
    linarith [mul_le_mul_of_nonneg_right h₁ hD₀,
      mul_le_mul_of_nonneg_right (release_le_transferred_mul E f steps D hD) hd₀]
  · have : IsEmpty ι := not_nonempty_iff.mp h
    rw [(availableEnergy_eq_zero_iff E f).mpr (fun i => isEmptyElim i)]
    simp [energy]

/-- If a single swap realizes the ground energy, averaging that pair releases exactly
half the available energy. This attains the uniform bound for an inverted two-cell grid. -/
lemma release_mix_eq_half_of_ground_swap (i j : ι)
    (h : energy (E ∘ swap i j) f = groundEnergy E f) :
    energy E f - energy E (mix f i j) = availableEnergy E f / 2 := by
  rw [energy_mix, h, availableEnergy]
  ring

/-- On two cells with the larger population at the higher energy, one exchange
attains the factor one half, including equality of populations or energy levels. -/
lemma release_mix_eq_half_of_two_cells (E f : Bool → ℝ)
    (hE : E false ≤ E true) (hf : f false ≤ f true) :
    energy E f - energy E (mix f false true) = availableEnergy E f / 2 := by
  apply release_mix_eq_half_of_ground_swap
  obtain ⟨σ, hσ⟩ := exists_groundEnergy E f
  refine le_antisymm ?_ (groundEnergy_le E f _)
  rw [hσ]
  have hne : σ false ≠ σ true := σ.injective.ne (by decide)
  have h := mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hE)
  cases h₀ : σ false <;> cases h₁ : σ true <;>
    simp [energy, h₀, h₁] at hne ⊢
  linarith

end KineticTheory.Gardner
