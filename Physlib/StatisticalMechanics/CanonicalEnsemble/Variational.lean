/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.StatisticalMechanics.CanonicalEnsemble.Finite

/-!
# Variational Helmholtz free energy

## i. Overview

For a finite canonical ensemble at positive temperature, the excess
Helmholtz free energy of any trial probability distribution over the
canonical equilibrium is exactly the thermal energy times its relative
entropy with respect to the equilibrium distribution.

The identity and the unique minimizing distribution give the classical
Gibbs variational principle, including trial distributions with zero
entries. We use the existing finite canonical partition function and
Gibbs inequality, not a separate ensemble.

## ii. Key results

* `CanonicalEnsemble.trialHelmholtzFreeEnergy_sub_eq`: exact free-energy excess.
* `CanonicalEnsemble.trialHelmholtzFreeEnergy_eq_iff`: unique equilibrium minimizer.
* `CanonicalEnsemble.trialHelmholtzFreeEnergy_pure_sub`: exact pure-state excess.

## iii. Table of contents

- A. Trial functionals and variational principle

## iv. References

* L. D. Landau & E. M. Lifshitz, Statistical Physics, Part 1, §31. [ref: landau_statphys1]
* D. Tong, Lectures on Statistical Physics, §1.3. [ref: tong_statistical_physics]
-/

@[expose] public section

namespace CanonicalEnsemble

open Real Temperature MeasureTheory
open scoped Temperature CanonicalEnsemble

/-! ## A. Trial functionals and variational principle -/

variable {ι : Type} [Fintype ι] [MeasurableSpace ι]
  (kB : BoltzmannConstant) (𝓒 : CanonicalEnsemble ι)

/-- The energy minus temperature times entropy of a trial distribution.
Normalization and nonnegativity are hypotheses on the variational lemmas. -/
noncomputable def trialHelmholtzFreeEnergy (T : Temperature) (p : ι → ℝ) : ℝ :=
  (∑ i, 𝓒.energy i * p i) + (kB : ℝ) * T.val * ∑ i, p i * Real.log (p i)

/-- Relative entropy against the canonical distribution. This formulation
allows zero trial entries since their contribution is zero. -/
noncomputable def canonicalRelativeEntropy (T : Temperature) (p : ι → ℝ) : ℝ :=
  (∑ i, p i * Real.log (p i)) - ∑ i, p i * Real.log (𝓒.probability kB T i)

variable [MeasurableSingletonClass ι] [𝓒.IsFinite] [Nonempty ι]

/-- The exact free-energy excess, in energy units rather than a dimensionless
relative entropy. It holds for any normalized trial weights; the sign
and equality results additionally require nonnegative weights. -/
lemma trialHelmholtzFreeEnergy_sub_eq (T : Temperature) (hT : 0 < T.val)
    (p : ι → ℝ) (hp1 : ∑ i, p i = 1) :
    𝓒.trialHelmholtzFreeEnergy kB T p - 𝓒.helmholtzFreeEnergy kB T =
      (kB : ℝ) * T.val * 𝓒.canonicalRelativeEntropy kB T p := by
  have hkβT : T.val * ((kB : ℝ) * (T.β kB : ℝ)) = 1 := by
    rw [kB_mul_beta kB T hT, mul_one_div, div_self (by exact_mod_cast hT.ne')]
  rw [trialHelmholtzFreeEnergy, helmholtzFreeEnergy_dof_zero kB 𝓒 T
    (IsFinite.dof_eq_zero (𝓒 := 𝓒)), canonicalRelativeEntropy,
    sum_mul_log_probability kB 𝓒 T p hp1]
  linear_combination -(∑ i, 𝓒.energy i * p i) * hkβT

/-- Existing Gibbs inequality gives the sign of the excess. -/
lemma canonicalRelativeEntropy_nonneg (T : Temperature) (p : ι → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    0 ≤ 𝓒.canonicalRelativeEntropy kB T p :=
  sub_nonneg.mpr (sum_mul_log_probability_le kB 𝓒 T p hp0 hp1)

/-- Strictness in the logarithm inequality also holds at a missing trial
state: its canonical probability is strictly positive. -/
private lemma strict_log_gap {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q)
    (hne : p ≠ q) : p * Real.log q - p * Real.log p < q - p := by
  rcases hp.eq_or_lt with h | h
  · rw [← h]
    simpa using hq
  · rw [← mul_sub, ← Real.log_div hq.ne' h.ne']
    have hn : q / p ≠ 1 := by
      intro he
      apply hne
      simpa using ((div_eq_iff h.ne').mp he).symm
    calc
      p * Real.log (q / p) < p * (q / p - 1) :=
        mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hq h) hn) h
      _ = q - p := by field_simp

/-- The relative entropy vanishes exactly at the canonical distribution,
including boundary points of the trial probability simplex. -/
lemma canonicalRelativeEntropy_eq_zero_iff (T : Temperature) (p : ι → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    𝓒.canonicalRelativeEntropy kB T p = 0 ↔ p = 𝓒.probability kB T := by
  constructor
  · intro hz
    by_contra! hne
    obtain ⟨i, hi⟩ : ∃ i, p i ≠ 𝓒.probability kB T i := by
      by_contra! hall
      exact hne (funext hall)
    have hq := probability_pos kB 𝓒 T
    have hle (j : ι) : p j * Real.log (𝓒.probability kB T j) -
        p j * Real.log (p j) ≤ 𝓒.probability kB T j - p j := by
      by_cases hj : p j = 𝓒.probability kB T j
      · simp [hj]
      · exact (strict_log_gap (hp0 j) (hq j) hj).le
    have hsum := Finset.sum_lt_sum
      (fun j (_ : j ∈ Finset.univ) => hle j)
      ⟨i, Finset.mem_univ i, strict_log_gap (hp0 i) (hq i) hi⟩
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_probability_eq_one,
      hp1, sub_self] at hsum
    unfold canonicalRelativeEntropy at hz
    linarith
  · rintro rfl
    unfold canonicalRelativeEntropy
    exact sub_self _

/-- At positive temperature equilibrium minimizes Helmholtz free energy. -/
lemma helmholtzFreeEnergy_le_trial (T : Temperature) (hT : 0 < T.val)
    (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    𝓒.helmholtzFreeEnergy kB T ≤ 𝓒.trialHelmholtzFreeEnergy kB T p := by
  apply sub_nonneg.mp
  rw [trialHelmholtzFreeEnergy_sub_eq kB 𝓒 T hT p hp1]
  exact mul_nonneg (mul_nonneg kB.val_nonneg (by exact_mod_cast hT.le))
    (canonicalRelativeEntropy_nonneg kB 𝓒 T p hp0 hp1)

/-- The canonical distribution is the unique minimizer at positive
temperature. The positive thermal scale is load-bearing. -/
lemma trialHelmholtzFreeEnergy_eq_iff (T : Temperature) (hT : 0 < T.val)
    (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    𝓒.trialHelmholtzFreeEnergy kB T p = 𝓒.helmholtzFreeEnergy kB T ↔
      p = 𝓒.probability kB T := by
  rw [← sub_eq_zero, trialHelmholtzFreeEnergy_sub_eq kB 𝓒 T hT p hp1,
    mul_eq_zero, canonicalRelativeEntropy_eq_zero_iff kB 𝓒 T p hp0 hp1]
  have hpos : 0 < (kB : ℝ) * T.val := mul_pos kB.val_pos (by exact_mod_cast hT)
  simp [hpos.ne']

/-- The pure trial at microstate j pays the exact surprisal of j
in thermal energy units. This also tests the zero-entry branch. -/
lemma trialHelmholtzFreeEnergy_pure_sub [DecidableEq ι] (T : Temperature)
    (hT : 0 < T.val) (j : ι) :
    𝓒.trialHelmholtzFreeEnergy kB T (fun i => if i = j then 1 else 0) -
      𝓒.helmholtzFreeEnergy kB T =
        -(kB : ℝ) * T.val * Real.log (𝓒.probability kB T j) := by
  have hp1 : ∑ i, (if i = j then (1 : ℝ) else 0) = 1 := by simp
  rw [trialHelmholtzFreeEnergy_sub_eq kB 𝓒 T hT _ hp1, canonicalRelativeEntropy]
  have hself : ∑ i, (if i = j then (1 : ℝ) else 0) *
      Real.log (if i = j then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i = j <;> simp [hi]
  have hcross : ∑ i, (if i = j then (1 : ℝ) else 0) *
      Real.log (𝓒.probability kB T i) = Real.log (𝓒.probability kB T j) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  rw [hself, hcross]
  ring

end CanonicalEnsemble
