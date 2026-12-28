/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.StatisticalMechanics.CanonicalEnsemble.Finite
public import Physlib.StatisticalMechanics.CanonicalEnsemble.BoundedSpectrum.ThirdLevel

/-!
# The maximal heat capacity under an energy cap

The largest heat capacity of a finite canonical ensemble whose energies span at most a width `W`.

## i. Overview

By the fluctuation-dissipation theorem the heat capacity of a finite canonical ensemble is `k_B`
times the Gibbs variance of the energies divided by `k_B T`. The bounds for the Gibbs variance
become bounds for the heat capacity, with `L = W / (k_B T)`. The heat capacity sets the
precision with which a system in equilibrium can measure its temperature, so the attaining spectra
are the best thermometers with a given number of levels and energy range.

## ii. Key results

- `heatCapacity_eq_gibbsVariance` identifies the heat capacity with the Gibbs variance.
- `heatCapacity_le_sq_div_four` is the bound `k_B * (W / (k_B T)) ^ 2 / 4`.
- `isGreatest_heatCapacity_iff` transfers every sharp bound to the heat capacity.
- `isGreatest_heatCapacity_twoLevel` is the maximal heat capacity when the cap binds.

## iii. Table of contents

- A. The heat capacity as a Gibbs variance
- B. The maximal heat capacity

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

/-!

## B. The maximal heat capacity

-/

/-- The canonical ensemble on finitely many microstates with the given energies. -/
noncomputable def ofFiniteEnergy (E : ι → ℝ) : CanonicalEnsemble ι where
  energy := E
  dof := 0
  μ := Measure.count
  energy_measurable := by fun_prop

instance (E : ι → ℝ) : IsFinite (ofFiniteEnergy E) where
  μ_eq_count := rfl
  dof_eq_zero := rfl
  phase_space_unit_eq_one := rfl

/-- The heat capacities at temperature `T` of all ensembles on `ι` whose energies lie within a
width `W`. -/
def widthCappedHeatCapacities (ι : Type) [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (T : Temperature) (W : ℝ) : Set ℝ :=
  {C | ∃ E : ι → ℝ, (∀ i j, E i - E j ≤ W) ∧ (ofFiniteEnergy E).heatCapacity kB T = C}

lemma widthCappedHeatCapacities_eq [Nonempty ι] (T : Temperature) (hT : 0 < T.val) (W : ℝ) :
    widthCappedHeatCapacities kB ι T W =
      (fun V => (kB : ℝ) * V) '' energyCappedVariances ι ((T.β kB : ℝ) * W) := by
  have hβ : 0 < (T.β kB : ℝ) := beta_pos kB T hT
  have key : ∀ E : ι → ℝ, (ofFiniteEnergy E).heatCapacity kB T =
      kB * gibbsVariance fun i => (T.β kB : ℝ) * E i := fun E =>
    heatCapacity_eq_gibbsVariance kB (ofFiniteEnergy E) T hT
  apply Set.Subset.antisymm
  · rintro _ ⟨E, hE, rfl⟩
    rw [key]
    refine Set.mem_image_of_mem _ ⟨fun i => (T.β kB : ℝ) * E i, fun i j => ?_, rfl⟩
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (hE i j) hβ.le
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨fun i => x i / (T.β kB : ℝ), fun i j => ?_, ?_⟩
    · rw [← sub_div, div_le_iff₀ hβ, mul_comm]
      exact hx i j
    · rw [key]
      simp only [mul_div_cancel₀ _ hβ.ne']

/-- A value is the maximal Gibbs variance exactly when `k_B` times it is the maximal heat
capacity. -/
lemma isGreatest_heatCapacity_iff [Nonempty ι] (T : Temperature) (hT : 0 < T.val) (W V : ℝ) :
    IsGreatest (widthCappedHeatCapacities kB ι T W) (kB * V) ↔
      IsGreatest (energyCappedVariances ι ((T.β kB : ℝ) * W)) V := by
  have hkB : 0 < (kB : ℝ) := kB.val_pos
  rw [widthCappedHeatCapacities_eq kB T hT]
  constructor
  · rintro ⟨⟨V', hV', h⟩, hup⟩
    have hVV : V' = V := mul_left_cancel₀ hkB.ne' h
    exact ⟨hVV ▸ hV', fun U hU => le_of_mul_le_mul_left (hup ⟨U, hU, rfl⟩) hkB⟩
  · rintro ⟨hV, hup⟩
    refine ⟨⟨V, hV, rfl⟩, ?_⟩
    rintro _ ⟨U, hU, rfl⟩
    exact mul_le_mul_of_nonneg_left (hup hU) hkB.le

/-- **Maximal heat capacity.** If the cap binds, and either there are at most `80000` levels or
the cap is at most `11.65 * k_B * T`, the best two-level spectrum has the largest heat capacity. -/
lemma isGreatest_heatCapacity_twoLevel [Nontrivial ι] (T : Temperature) (hT : 0 < T.val)
    {W : ℝ} (hW : 0 < W) (hb : CapBinds (Fintype.card ι) ((T.β kB : ℝ) * W))
    (hsmall : Fintype.card ι ≤ 80000 ∨ (T.β kB : ℝ) * W ≤ 11.65)
    {k m : ℕ} (hn : k + m = Fintype.card ι)
    (h1 : (m : ℝ) * (m - 1) * exp (-((T.β kB : ℝ) * W)) ^ 2 ≤ k * (k + 1))
    (h2 : (k : ℝ) * (k - 1) ≤ m * (m + 1) * exp (-((T.β kB : ℝ) * W)) ^ 2) :
    IsGreatest (widthCappedHeatCapacities kB ι T W)
      (kB * twoLevelVariance k m ((T.β kB : ℝ) * W)) :=
  (isGreatest_heatCapacity_iff kB T hT W _).2
    (isGreatest_twoLevelVariance (mul_pos (beta_pos kB T hT) hW) hb hsmall hn h1 h2)

end CanonicalEnsemble.BoundedSpectrum
