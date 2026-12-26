/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.ResetQutrit

/-!
# Spectral width required by adaptive reset tests

## i. Overview

A bounded eigenvalue ratio forces a reverse relative entropy estimate.
Consequently even a rate-dependent probe must perturb many eigenvalues
to see a failure near the reset rate.

## ii. Key results

- `bounded_ratio` compares forward and reverse relative entropy summands.
- `narrow_pass` certifies every spectrum supported on a small perturbation.

## iii. Table of contents

- A. Scalar comparison
- B. Quantum implication

## iv. References

Uses the spectral identities in ResetSpectrum.
-/

@[expose] public section
noncomputable section
open Finset Real
namespace QuantumRelaxation.UniformReset

/-! ## A. Scalar comparison -/

lemma bounded_ratio {x B : ℝ} (hx : 0 < x) (hb : 0 ≤ B) (hl : log x ≤ B) :
    x * log x - (x-1) ≤ (1+B) * (x-1-log x) := by
  let f := fun z : ℝ => (1+B) * (z-1-log z) - (z * log z - (z-1))
  let d := fun z : ℝ => (1+B) * (1-z⁻¹) - log z
  have hd (z : ℝ) (hz : 0 < z) : HasDerivAt f (d z) z := by
    have hi := hasDerivAt_id' z
    have hg := hasDerivAt_log hz.ne'
    have hh := (((hi.sub_const 1).sub hg).const_mul (1+B)).sub
      ((hi.mul hg).sub (hi.sub_const 1))
    convert hh using 1
    simp [d,hz.ne']
  have hf : f 1 = 0 := by simp [f]
  apply sub_nonneg.mp
  change 0 ≤ f x
  rw [← hf]
  rcases le_total x 1 with h | h
  · have ha : AntitoneOn f (Set.Icc x 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := d) (convex_Icc _ _)
        (fun z hz => (hd z (hx.trans_le hz.1)).continuousAt.continuousWithinAt)
        (fun z hz => (hd z (hx.trans_le (interior_subset hz).1)).hasDerivWithinAt) ?_
      rw [interior_Icc]
      intro z hz
      have hp := hx.trans hz.1
      have h1 := log_le_sub_one_of_pos (inv_pos.mpr hp)
      rw [log_inv] at h1
      have h2 : 1 ≤ z⁻¹ := (one_le_inv₀ hp).mpr hz.2.le
      unfold d
      nlinarith
    exact ha ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h
  have hm : MonotoneOn f (Set.Icc 1 x) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Icc _ _)
      (fun z hz => (hd z (zero_lt_one.trans_le hz.1)).continuousAt.continuousWithinAt)
      (fun z hz => (hd z (zero_lt_one.trans_le (interior_subset hz).1)).hasDerivWithinAt) ?_
    rw [interior_Icc]
    intro z hz
    have hp := zero_lt_one.trans hz.1
    have h1 := (log_le_log hp hz.2.le).trans hl
    have h2 := log_le_sub_one_of_pos hp
    unfold d
    apply nonneg_of_mul_nonneg_left _ hp
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hz.1.le)]
  exact hm ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h

/-! ## B. Quantum implication -/

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {u : ℝ} {S : Finset ι}

/-- Rational target approaching the reset rate from above. -/
def target (b : ℕ) : ℝ := 1 + 1 / ((b : ℝ) + 1)

lemma capped (hu : 0 < u) (hn : ∑ _i : ι, u = 1) (p : ι → ℝ)
    (hp : ∀ i, 0 < p i) (ht : ∑ i, p i = 1) (b : ℕ)
    (hc : ∀ i, p i ≤ 2^b * u) : target b * entropy u p ≤ loss u p := by
  have h (i : ι) :
      (b+2 : ℝ) * (p i * log (p i/u)) ≤
        (b+1 : ℝ) * ((p i-u)*log (p i/u)) + (b+2 : ℝ) * (p i-u) := by
    have hl : log (p i/u) ≤ (b : ℝ) := by
      refine (log_le_log (div_pos (hp i) hu) ((div_le_iff₀ hu).mpr (hc i))).trans ?_
      rw [log_pow]
      have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      exact (mul_le_of_le_one_right (by positivity) (by linarith))
    have hh := mul_le_mul_of_nonneg_left (bounded_ratio (div_pos (hp i) hu)
      (by positivity) hl) hu.le
    simp only [mul_sub,← mul_assoc,mul_div_cancel₀ _ hu.ne',mul_one] at hh
    have he : u * (1 + (b:ℝ)) * (p i/u) = (1+(b:ℝ))*p i := by field_simp
    linarith [he]
  have hs := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_sub_distrib,ht,hn] at hs
  unfold target entropy loss
  field_simp
  linarith

lemma narrow_pass (e : OrthonormalBasis ι ℂ H) (hu : 0 < u) (hn : ∑ _i : ι, u = 1)
    (ρ : Density ι H) (hp : ∀ i, 0 < ρ.p i) (hl : Localized u ρ.p S)
    {b : ℕ} (hs : S.card ≤ 2^b) :
    target b * relative e ρ (fun _ => u) ≤
      dissipation e ρ (fun _ => u) (refresh fun _ => u) := by
  obtain ⟨hd,hi⟩ := spectral e hu hn ρ hp
  rw [hd,hi]
  apply capped hu hn _ hp ρ.norm
  intro i
  by_cases h : i ∈ S
  · have ht := single_le_sum (f := ρ.p) (fun j _ => ρ.pos j) h
    rw [local_mass hn ρ.norm hl] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hu.le)
  rw [hl i h]
  exact le_mul_of_one_le_left hu.le (one_le_pow₀ (by norm_num))

end QuantumRelaxation.UniformReset
