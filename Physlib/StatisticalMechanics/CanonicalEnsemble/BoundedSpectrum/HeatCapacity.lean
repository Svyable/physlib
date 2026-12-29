/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.StatisticalMechanics.CanonicalEnsemble.Finite
public import Physlib.StatisticalMechanics.CanonicalEnsemble.BoundedSpectrum.Basic

/-!
# The heat capacity of a bounded spectrum

The heat capacity of a finite canonical ensemble whose energies span at most a width `W`.

## i. Overview

By the fluctuation-dissipation theorem the heat capacity of a finite canonical ensemble is `k_B`
times the Gibbs variance of the energies divided by `k_B T`. The bounds for the Gibbs variance
become bounds for the heat capacity, with `L = W / (k_B T)`. The heat capacity sets the
precision with which a system in equilibrium can measure its temperature.

## ii. Key results

- `heatCapacity_eq_gibbsVariance` identifies the heat capacity with the Gibbs variance.
- `heatCapacity_le_sq_div_four` is the bound `k_B * (W / (k_B T)) ^ 2 / 4`.

## iii. Table of contents

- A. The heat capacity as a Gibbs variance

## iv. References

* L. A. Correa, M. Mehboudi, G. Adesso and A. Sanpera, Individual quantum probes for optimal
  thermometry, Phys. Rev. Lett. 114, 220405 (2015), arXiv:1411.2437.
-/

@[expose] public section

namespace CanonicalEnsemble.BoundedSpectrum

open Real Temperature MeasureTheory

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  (kB : BoltzmannConstant) (𝓒 : CanonicalEnsemble ι)

/-!

## A. The heat capacity as a Gibbs variance

-/

/-- The heat capacity is `k_B` times the Gibbs variance of the energies in units of `k_B T`. -/
lemma heatCapacity_eq_gibbsVariance [𝓒.IsFinite] [Nonempty ι] (T : Temperature)
    (hT : 0 < T.val) :
    𝓒.heatCapacity kB T = kB * gibbsVariance fun i => (T.β kB : ℝ) * 𝓒.energy i := by
  have hkB : (kB : ℝ) ≠ 0 := kB.val_ne_zero
  have hT' : (T.val : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have hβ : (T.β kB : ℝ) = 1 / ((kB : ℝ) * (T.val : ℝ)) := β_toReal kB T
  rw [fluctuation_dissipation_theorem_finite kB 𝓒 T hT, energyVariance_of_fintype,
    meanEnergy_of_fintype, gibbsVariance_eq_moments]
  have hp : ∀ f : ι → ℝ, ∑ i, f i * 𝓒.probability kB T i =
      (∑ i, f i * exp (-((T.β kB : ℝ) * 𝓒.energy i))) /
        ∑ i, exp (-((T.β kB : ℝ) * 𝓒.energy i)) := fun f => by
    simp only [probability, mathematicalPartitionFunction_of_fintype, Finset.sum_div,
      mul_div_assoc, neg_mul]
  have e1 : ∑ i, ((T.β kB : ℝ) * 𝓒.energy i) ^ 2 * exp (-((T.β kB : ℝ) * 𝓒.energy i)) =
      (T.β kB : ℝ) ^ 2 * ∑ i, 𝓒.energy i ^ 2 * exp (-((T.β kB : ℝ) * 𝓒.energy i)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, (T.β kB : ℝ) * 𝓒.energy i * exp (-((T.β kB : ℝ) * 𝓒.energy i)) =
      (T.β kB : ℝ) * ∑ i, 𝓒.energy i * exp (-((T.β kB : ℝ) * 𝓒.energy i)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hp, hp, e1, e2, mul_div_assoc, mul_div_assoc, mul_pow, ← mul_sub, hβ]
  field_simp

/-- Energies within a width `W` give heat capacity at most `k_B * (β * W) ^ 2 / 4`. -/
lemma heatCapacity_le_sq_div_four [𝓒.IsFinite] [Nonempty ι] (T : Temperature)
    (hT : 0 < T.val) (W : ℝ) (hW : ∀ i j, 𝓒.energy i - 𝓒.energy j ≤ W) :
    𝓒.heatCapacity kB T ≤ kB * (((T.β kB : ℝ) * W) ^ 2 / 4) := by
  rw [heatCapacity_eq_gibbsVariance kB 𝓒 T hT]
  refine mul_le_mul_of_nonneg_left (gibbsVariance_le_sq_div_four_of_width _ _ fun i j => ?_)
    kB.val_nonneg
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (hW i j) (beta_pos kB T hT).le

end CanonicalEnsemble.BoundedSpectrum
