/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.StatisticalMechanics.CanonicalEnsemble.Variational
public import Physlib.StatisticalMechanics.ReversibleGap
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.LindbladReset

/-!

# Thermalization on reversible networks

A single classical gap controls population errors and intersector coherence.

## i. Overview

Jumps have definite source and destination sectors. Rates may vanish and need not
be uniform. For a coherence of definite Hamiltonian frequency the exact damping
rate is half the sum of the two outgoing intensities, including self-jumps.
A centered indicator test bounds this from below by half the classical gap.
The free energy here is the trial Helmholtz functional of the measured populations.

## ii. Key results

- `network_coherence` gives the full complex evolution without detailed balance.
- `coherence_gap_bound` and `population_gap_bound` use the same Poincaré inequality.
- `thermal_free_energy` bounds the free energy excess, allowing zero populations.

## iii. Table of contents

- A. Coherence
- B. Population relaxation
- C. Helmholtz free energy

## iv. References

The generator, flow and variational conventions are those of the imported modules.

-/

@[expose] public section

noncomputable section

open scoped ComplexOrder
open Finset UnitaryOneParameterGroup ReversibleFlow

namespace PhyslibAlpha.ProbabilisticTheory.LindbladTransport

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {P : ι → (H →L[ℂ] H)} {L : ι × ι → (H →L[ℂ] H)} {r : ι → ι → ℝ}
variable {q : ι → ℝ} {g : ℝ}

/-! ## A. Coherence -/

/-- Includes self-jumps, which can damp coherence while preserving populations. -/
def damping (r : ι → ι → ℝ) (i j : ι) : ℝ := ((∑ k, r i k) + ∑ k, r j k) / 2

private lemma intensity_left (h : SectorJumps P L r) (i : ι) :
    (∑ a, star (L a) * L a) * P i = (∑ k, r i k) • P i := by
  rw [Fintype.sum_prod_type, sum_mul, sum_eq_single i]
  · simp [sum_mul, h.source, h.sector, sum_smul]
  · intro k _ hk
    simp [sum_mul, h.source, h.sector, hk]
  · simp

private lemma intensity_right (h : SectorJumps P L r) (i : ι) :
    P i * (∑ a, star (L a) * L a) = (∑ k, r i k) • P i := by
  rw [Fintype.sum_prod_type, mul_sum, sum_eq_single i]
  · simp [mul_sum, h.source, h.sector, sum_smul]
  · intro k _ hk
    simp [mul_sum, h.source, h.sector, Ne.symm hk]
  · simp

variable (ℏ : ℝ) (Hm : Observable (H →L[ℂ] H))
variable {A : H →L[ℂ] H} {i j : ι} {ν : ℝ}

/-- The jump gain vanishes on a cross-sector block. The two losses add. -/
lemma network_generator (h : SectorJumps P L r) (hp : ∀ k, star (P k) = P k)
    (hne : i ≠ j) (hi : P i * A = A) (hj : A * P j = A) :
    lindbladGenerator ℏ Hm L A =
      A * G ℏ Hm - G ℏ Hm * A - damping r i j • A := by
  let M := ∑ a, star (L a) * L a
  have hl : M * A = (∑ k, r i k) • A := by
    calc
      _ = M * (P i * A) := by rw [hi]
      _ = _ := by rw [← mul_assoc, intensity_left h, smul_mul_assoc, hi]
  have hr : A * M = (∑ k, r j k) • A := by
    calc
      _ = A * P j * M := by rw [hj]
      _ = _ := by rw [mul_assoc, intensity_right h, mul_smul_comm, hj]
  rw [lindbladGenerator_apply, Ring.lie_def, lindbladDissipator_apply,
    no_gain h hp hne hi hj, hl, hr, ← add_smul, zero_sub, ← sub_eq_add_neg]
  have ht : (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by simp
  rw [ht, Complex.coe_smul, smul_smul, damping, div_eq_inv_mul]

/-- Exact complex mode for arbitrary directed sector jumps. -/
lemma network_coherence (h : SectorJumps P L r) (hp : ∀ k, star (P k) = P k)
    (hne : i ≠ j) (hi : P i * A = A) (hj : A * P j = A)
    (hν : A * G ℏ Hm - G ℏ Hm * A = (ν * Complex.I) • A) (t : ℝ) :
    lindbladEvolution ℏ Hm L t A =
      Complex.exp (t * (ν * Complex.I - damping r i j)) • A := by
  apply evolve_mode
  rw [network_generator ℏ Hm h hp hne hi hj, hν, sub_smul, Complex.coe_smul]

/-- Exact damping of a coherence, with no reversibility condition. -/
lemma network_coherence_norm (h : SectorJumps P L r) (hp : ∀ k, star (P k) = P k)
    (hne : i ≠ j) (hi : P i * A = A) (hj : A * P j = A)
    (hν : A * G ℏ Hm - G ℏ Hm * A = (ν * Complex.I) • A) (t : ℝ) :
    ‖lindbladEvolution ℏ Hm L t A‖ = Real.exp (-(damping r i j * t)) * ‖A‖ := by
  rw [network_coherence ℏ Hm h hp hne hi hj hν, norm_smul, Complex.norm_exp]
  simp [mul_comm (damping r i j) t]

/-- The classical gap alone guarantees at least half its rate on every such block. -/
lemma coherence_gap_bound (h : SectorJumps P L r) (hp : ∀ k, star (P k) = P k)
    (hne : i ≠ j) (hi : P i * A = A) (hj : A * P j = A)
    (hν : A * G ℏ Hm - G ℏ Hm * A = (ν * Complex.I) • A)
    (hq : ∀ k, 0 < q k) (hm : ∑ k, q k = 1) (hr : ∀ k, 0 ≤ r k k)
    (hb : ∀ k l, q k * r k l = q l * r l k)
    (hg : Gap (fun k l => q k * r k l) q g) (hg0 : 0 ≤ g) {t : ℝ} (ht : 0 ≤ t) :
    ‖lindbladEvolution ℏ Hm L t A‖ ≤ Real.exp (-(g / 2 * t)) * ‖A‖ := by
  rw [network_coherence_norm ℏ Hm h hp hne hi hj hν]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [Real.exp_le_exp, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (gap_pair hq hm hr hb hg hg0 hne) (by norm_num)) ht

/-! ## B. Population relaxation -/

variable (ω : (H →L[ℂ] H) →L[ℝ] ℝ)

omit [DecidableEq ι] in
/-- Completeness and a normalized readout give mass one at every time. -/
lemma population_mass (htot : ∑ k, P k = 1) (hw : ω 1 = 1)
    (J : ι × ι → (H →L[ℂ] H)) (s : ℝ) :
    ∑ k, population ℏ Hm J P ω s k = 1 := by
  unfold population
  rw [← map_sum, ← map_sum, htot, lindbladEvolution_apply_one, hw]

/-- Chi-squared population error for an arbitrary reversible network. -/
lemma population_gap_bound (h : SectorJumps P L r) (hc : ∀ k, Commute (P k) (G ℏ Hm))
    (htot : ∑ k, P k = 1) (hw : ω 1 = 1) (hq : ∀ k, 0 < q k) (hm : ∑ k, q k = 1)
    (hb : ∀ k l, q k * r k l = q l * r l k)
    (hg : Gap (fun k l => q k * r k l) q g) {t : ℝ} (ht : 0 ≤ t) :
    quadratic q (fun k => ratio ℏ Hm ω q L P t k - 1) ≤
      Real.exp (-(2 * g * t)) * quadratic q (fun k => ratio ℏ Hm ω q L P 0 k - 1) := by
  refine gap_decay (x := fun s k => ratio ℏ Hm ω q L P s k - 1) hb hg
    (fun s => centered_evolves (population_reversible ℏ Hm ω q h hc hq hb s)) ?_ ht
  intro s
  simp only [ratio, mul_sub, mul_div_cancel₀ _ (hq _).ne', mul_one, sum_sub_distrib,
    population_mass ℏ Hm ω htot hw, hm, sub_self]

open Filter Topology

/-- Positive gap implies convergence of the full weighted square error to zero. -/
lemma population_gap_tendsto (h : SectorJumps P L r) (hc : ∀ k, Commute (P k) (G ℏ Hm))
    (htot : ∑ k, P k = 1) (hw : ω 1 = 1) (hq : ∀ k, 0 < q k) (hm : ∑ k, q k = 1)
    (hb : ∀ k l, q k * r k l = q l * r l k)
    (hg : Gap (fun k l => q k * r k l) q g) (hg0 : 0 < g) :
    Tendsto (fun t => quadratic q (fun k => ratio ℏ Hm ω q L P t k - 1)) atTop (𝓝 0) := by
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (mul_pos (by norm_num : (0 : ℝ) < 2) hg0))
  have hu := he.mul_const (quadratic q (fun k => ratio ℏ Hm ω q L P 0 k - 1))
  rw [zero_mul] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · exact Eventually.of_forall fun _ => sum_nonneg fun k _ => mul_nonneg (hq k).le (sq_nonneg _)
  · exact (eventually_ge_atTop 0).mono fun _ ht =>
      population_gap_bound ℏ Hm ω h hc htot hw hq hm hb hg ht

/-! ## C. Helmholtz free energy -/

/-- Complete positivity sends each sector projection to a positive observable. -/
lemma population_nonneg (h : SectorJumps P L r) (hp : ∀ k, star (P k) = P k)
    (hw : ∀ B, 0 ≤ B → 0 ≤ ω B) {t : ℝ} (ht : 0 ≤ t) (k : ι) :
    0 ≤ population ℏ Hm L P ω t k := by
  have hk : 0 ≤ P k := by
    have ha := star_mul_self_nonneg (P k)
    rw [hp k, h.sector, ite_eq_left rfl] at ha
    exact ha
  apply hw
  exact map_nonneg (isCompletelyPositive_lindbladEvolution ℏ Hm L ht).toCompletelyPositiveMap hk

open Temperature
open scoped Temperature CanonicalEnsemble

variable {κ : Type} [Fintype κ] [DecidableEq κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] [Nonempty κ]
  {D : κ → (H →L[ℂ] H)} {J : κ × κ → (H →L[ℂ] H)} {a : κ → κ → ℝ}

/-- The measured Helmholtz excess is bounded by the initial chi-squared error
times the thermal energy and the exponential factor associated with twice the gap. -/
lemma thermal_free_energy (kB : BoltzmannConstant) (C : CanonicalEnsemble κ) [C.IsFinite]
    (T : Temperature) (hT : 0 < T.val)
    (h : SectorJumps D J a) (hp : ∀ k, star (D k) = D k)
    (hc : ∀ k, Commute (D k) (G ℏ Hm)) (htot : ∑ k, D k = 1)
    (hw : ω 1 = 1) (hpos : ∀ B, 0 ≤ B → 0 ≤ ω B)
    (hb : ∀ k l, C.probability kB T k * a k l = C.probability kB T l * a l k)
    (hg : Gap (fun k l => C.probability kB T k * a k l) (C.probability kB T) g)
    {t : ℝ} (ht : 0 ≤ t) :
    let π := C.probability kB T
    let F := C.trialHelmholtzFreeEnergy kB T (population ℏ Hm J D ω t)
    0 ≤ F - C.helmholtzFreeEnergy kB T ∧
      F - C.helmholtzFreeEnergy kB T ≤ (kB : ℝ) * T.val *
        (Real.exp (-(2 * g * t)) * quadratic π (fun k => ratio ℏ Hm ω π J D 0 k - 1)) := by
  have hq := C.probability_pos kB T
  have hm := C.sum_probability_eq_one kB T
  have hn := population_nonneg ℏ Hm ω h hp hpos ht
  have ht1 := population_mass ℏ Hm ω htot hw J t
  constructor
  · exact sub_nonneg.mpr (C.helmholtzFreeEnergy_le_trial kB T hT _ hn ht1)
  · change C.trialHelmholtzFreeEnergy kB T (population ℏ Hm J D ω t) -
      C.helmholtzFreeEnergy kB T ≤ _
    rw [C.trialHelmholtzFreeEnergy_sub_eq kB T hT _ ht1]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg kB.val_nonneg (by exact_mod_cast hT.le))
    exact (entropy_le_quadratic hn hq ht1 hm).trans
      (population_gap_bound ℏ Hm ω h hc htot hw hq hm hb hg ht)

/-- The trial free energy converges to the canonical Helmholtz value for positive gap. -/
lemma thermal_free_energy_tendsto (kB : BoltzmannConstant) (C : CanonicalEnsemble κ)
    [C.IsFinite] (T : Temperature) (hT : 0 < T.val)
    (h : SectorJumps D J a) (hp : ∀ k, star (D k) = D k)
    (hc : ∀ k, Commute (D k) (G ℏ Hm)) (htot : ∑ k, D k = 1)
    (hw : ω 1 = 1) (hpos : ∀ B, 0 ≤ B → 0 ≤ ω B)
    (hb : ∀ k l, C.probability kB T k * a k l = C.probability kB T l * a l k)
    (hg : Gap (fun k l => C.probability kB T k * a k l) (C.probability kB T) g)
    (hg0 : 0 < g) :
    Tendsto (fun t => C.trialHelmholtzFreeEnergy kB T (population ℏ Hm J D ω t))
      atTop (𝓝 (C.helmholtzFreeEnergy kB T)) := by
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (mul_pos (by norm_num : (0 : ℝ) < 2) hg0))
  let π := C.probability kB T
  have hu := ((he.mul_const (quadratic π (fun k => ratio ℏ Hm ω π J D 0 k - 1))).const_mul
    ((kB : ℝ) * T.val)).add_const (C.helmholtzFreeEnergy kB T)
  rw [zero_mul, mul_zero, zero_add] at hu
  have bound := fun {t : ℝ} (ht : 0 ≤ t) =>
    thermal_free_energy ℏ Hm ω kB C T hT h hp hc htot hw hpos hb hg ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · exact (eventually_ge_atTop 0).mono fun _ ht => sub_nonneg.mp (bound ht).1
  · exact (eventually_ge_atTop 0).mono fun _ ht => sub_le_iff_le_add.mp (bound ht).2

end PhyslibAlpha.ProbabilisticTheory.LindbladTransport
