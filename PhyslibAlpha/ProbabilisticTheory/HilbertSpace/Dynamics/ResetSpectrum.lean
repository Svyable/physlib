/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.EntropyObstruction

/-!
# Entropy production of the uniform reset channel

## i. Overview

For a uniform stationary state, the entropy and its dissipation depend only
on the spectrum, including when the input has coherence in the site basis.

## ii. Key results

- `spectral` gives the forward and symmetrized relative entropies.
- `diagonal_iff` eliminates all basis choices from the quantum inequality.

## iii. Table of contents

- A. Spectral identities
- B. Reduction to probabilities

## iv. References

Uses the lifted flux formula of QuantumEntropy.
-/

@[expose] public section
noncomputable section
open Finset Real ReversibleFlow ReversibleFlow.Overlap
namespace QuantumRelaxation.UniformReset

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : OrthonormalBasis ι ℂ H) {u : ℝ}

/-! ## A. Spectral identities -/

/-- Trace entropy relative to the uniform state of mass u per site. -/
def entropy (u : ℝ) (p : ι → ℝ) := ∑ i, p i * log (p i / u)

/-- Symmetrized relative entropy. -/
def loss (u : ℝ) (p : ι → ℝ) := ∑ i, (p i - u) * log (p i / u)

lemma spectral (hu : 0 < u) (hn : ∑ _i : ι, u = 1) (ρ : Density ι H)
    (hp : ∀ i, 0 < ρ.p i) :
    relative e ρ (fun _ => u) = entropy u ρ.p ∧
    dissipation e ρ (fun _ => u) (refresh fun _ => u) = loss u ρ.p := by
  have h := reset_network hu (fun _ : ι => le_rfl) hn
  have ht : ∑ i, read e ρ i = 1 := by
    unfold read
    rw [sum_comm]
    simp only [← sum_mul,cols,one_mul,ρ.norm]
  constructor
  · rw [relative_lift e ρ h.positive hp,Fintype.sum_prod_type,sum_comm]
    simp only [weighted_ratio e ρ h.positive]
    simp only [ratio,← sum_mul,cols,one_mul,entropy]
  have hf (i a : ι) : flux e ρ (fun _ => u) (refresh fun _ => u) (i,a) =
      weights e ρ i a * (u - ρ.p a) := by
    rw [flux_formula e ρ h]
    simp only [refresh,← mul_sum,ht,mul_one,hn,one_mul]
  rw [← neg_inj,dissipation,conductance,← pairing _ (symmetry h.balance (weights e ρ)),
    Fintype.sum_prod_type,sum_comm,loss,← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  change ∑ i, flux e ρ (fun _ => u) (refresh fun _ => u) (i,a) * log (ρ.p a / u) = _
  simp only [hf,← sum_mul,cols,one_mul,← neg_mul,neg_sub]

/-! ## B. Reduction to probabilities -/

lemma diagonal_iff (hu : 0 < u) (hn : ∑ _i : ι, u = 1) (t : ℝ) :
    Admissible e (fun _ => u) (refresh fun _ => u) t ↔
      ∀ p : ι → ℝ, (∀ i, 0 < p i) → ∑ i, p i = 1 → t * entropy u p ≤ loss u p := by
  constructor
  · intro h p hp ht
    let ρ : Density ι H := ⟨e,p,fun i => (hp i).le,ht⟩
    obtain ⟨hd,hi⟩ := spectral e hu hn ρ hp
    simpa only [hd,hi] using h ρ hp
  intro h ρ hp
  obtain ⟨hd,hi⟩ := spectral e hu hn ρ hp
  rw [hd,hi]
  exact h ρ.p hp ρ.norm

end QuantumRelaxation.UniformReset
