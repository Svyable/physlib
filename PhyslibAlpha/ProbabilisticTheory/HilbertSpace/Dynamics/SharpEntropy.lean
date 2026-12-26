/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.LindbladEntropy
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.OptimalEntropy

/-!
# Optimal entropy production for rank-one Lindblad jumps

The finite-test optimum controls the full dual orbit.

## i. Overview

Identify the variational coefficient with the greatest constant for the
Heisenberg generator and integrate using frozen spectral projections.

## ii. Key results

- `optimal_generator` gives sharpness for the generator.
- `optimal_contraction` applies that same constant to singular initial states.

## iii. Table of contents

- A. Generator
- B. Dynamics

## iv. References

This uses the conventions of the imported Lindblad entropy module.
-/

@[expose] public section
noncomputable section

open PhyslibAlpha.ProbabilisticTheory PhyslibAlpha.ProbabilisticTheory.LindbladTransport
open scoped ComplexOrder
open UnitaryOneParameterGroup
open ReversibleFlow.Overlap

namespace QuantumRelaxation

variable {ι H : Type*} [Fintype ι] [Nontrivial ι] [NormedAddCommGroup H]
variable [InnerProductSpace ℂ H] [CompleteSpace H] [DecidableEq ι]
variable (e : OrthonormalBasis ι ℂ H) (ℏ : ℝ) (Hm : Observable (H →L[ℂ] H))
variable {q : ι → ℝ} {r : ι → ι → ℝ} {m g : ℝ}

/-! ## A. Generator -/

/-- Greatest uniform constant for the genuine expected log generator. -/
lemma optimal_generator (h : Network q r m g) (hc : ∀ i, Commute (proj (e i)) (G ℏ Hm)) :
    IsGreatest {k : ℝ | ∀ ρ : Density ι H, (∀ i, 0 < ρ.p i) →
      k * relative e ρ q ≤ -(expect ρ (lindbladGenerator ℏ Hm (transition e r)
        (spectralLog ρ.basis ρ.p - spectralLog e q))).re} (optimum e q r) := by
  have hs := sharp_constant e h.positive h.norm h.rates
  constructor
  · intro ρ hp
    rw [generator_entropy e ρ ℏ Hm h hc hp, Complex.ofReal_re, neg_neg]
    exact hs.1 ρ hp
  intro k hk
  apply hs.2
  intro ρ hp
  have hl := hk ρ hp
  rw [generator_entropy e ρ ℏ Hm h hc hp, Complex.ofReal_re, neg_neg] at hl
  exact hl

/-! ## B. Dynamics -/

/-- Integrate the optimal modified logarithmic Sobolev constant. -/
lemma optimal_contraction {ρt : ℝ → Density ι H} (h : Network q r m g)
    (hc : ∀ i, Commute (proj (e i)) (G ℏ Hm))
    (path : ∀ t, 0 ≤ t → ∀ A, expect (ρt t) A =
      expect (ρt 0) (lindbladEvolution ℏ Hm (transition e r) t A))
    {t : ℝ} (ht : 0 ≤ t) :
    relative e (ρt t) q ≤ Real.exp (-(optimum e q r * t)) * relative e (ρt 0) q := by
  have hf := lindblad_flow e ℏ Hm h hc path
  have hk : Admissible e q r (optimum e q r) := (sharp_constant e h.positive h.norm h.rates).1
  refine comparison (D := fun s => relative e (ρt s) q) ht ?_ ?_
  · apply ContinuousOn.mono _ (Set.Icc_subset_Ici_self : Set.Icc 0 t ⊆ Set.Ici 0)
    exact hf.entropy.sub
      (continuousOn_finsetSum _ fun i _ => (hf.populations i).mul_const _)
  intro s hs
  refine ⟨fun u => frozen e (ρt s) q (ρt u), _, ?_, ?_,
    frozen_derivative e h hf hs.1, neg_le_neg (hk _ (faithful e h hf hs.1))⟩
  · simp only [frozen, relative, read_self]
  · intro u _
    exact sub_le_sub (tangent (ρt u) (ρt s) (faithful e h hf hs.1)) le_rfl

end QuantumRelaxation
