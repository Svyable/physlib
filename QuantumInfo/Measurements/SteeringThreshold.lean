/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringSupport

/-!
# Exact white-noise thresholds for bounded ensembles

A maximum of support ratios gives the sharp visibility for each positive label budget.

## i. Overview

Scale the three observables together, with visibility one at the original triple.
For a fixed parent take the infimum of support divided by positive demand, capped
at one. The largest parent value is attained, including for degenerate triples.
The complementary noise fraction is the first point where four labels suffice.

## ii. Key results

- `Steering.optimal_parent` proves attainment of the variational formula.
- `Steering.label_visibility_iff` gives both directions for any positive label budget.
- `Steering.collapse_iff` and `Steering.collapse_least` include the noise endpoint.
- `Steering.collapse_rescale` computes the remaining noise after an initial attenuation.

## iii. Table of contents

- A. The ratio for one parent
- B. Optimization and attainment
- C. Critical white noise

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

variable {n : ℕ} {A B C : HermitianMat Qubit ℂ} {t : ℝ}

/-! ## A. The ratio for one parent -/

/-- The unit cap and the constraints from all directions with strictly positive demand. -/
def supportRatios (A B C : HermitianMat Qubit ℂ) (G : Fin n → HermitianMat Qubit ℂ) : Set ℝ :=
  insert 1 {r | ∃ f, 0 < demand A B C f ∧ r = budget G f / demand A B C f}

/-- The radial extent of the three reports in a single generator zonotope. -/
def parentMargin (A B C : HermitianMat Qubit ℂ) (G : Fin n → HermitianMat Qubit ℂ) : ℝ :=
  sInf (supportRatios A B C G)

lemma budget_nonneg (G : Fin n → HermitianMat Qubit ℂ) (f : HermitianMat Qubit ℂ →L[ℝ] ℝ) :
    0 ≤ budget G f := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

lemma ratios_below (A B C : HermitianMat Qubit ℂ) (G : Fin n → HermitianMat Qubit ℂ) :
    0 ∈ lowerBounds (supportRatios A B C G) := by
  rintro _ (rfl | ⟨f, hf, rfl⟩)
  · norm_num
  · exact div_nonneg (budget_nonneg G f) hf.le

lemma margin_bounds (A B C : HermitianMat Qubit ℂ) (G : Fin n → HermitianMat Qubit ℂ) :
    parentMargin A B C G ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : (1 : ℝ) ∈ supportRatios A B C G := Set.mem_insert _ _
  exact ⟨le_csInf ⟨1, h1⟩ (ratios_below A B C G),
    csInf_le ⟨0, ratios_below A B C G⟩ h1⟩

lemma margin_iff (G : Fin n → HermitianMat Qubit ℂ) (ht : 0 ≤ t) :
    t ≤ parentMargin A B C G ↔ t ≤ 1 ∧ ∀ f, t * demand A B C f ≤ budget G f := by
  constructor
  · intro h
    refine ⟨h.trans (margin_bounds A B C G).2, fun f => ?_⟩
    rcases le_or_gt (demand A B C f) 0 with hf | hf
    · exact (mul_nonpos_of_nonneg_of_nonpos ht hf).trans (budget_nonneg _ _)
    · apply (le_div_iff₀ hf).mp
      exact h.trans (csInf_le ⟨0, ratios_below A B C G⟩ (Or.inr ⟨f, hf, rfl⟩))
  · rintro ⟨h, he⟩
    refine le_csInf ⟨1, Set.mem_insert _ _⟩ ?_
    rintro _ (rfl | ⟨f, hf, rfl⟩)
    · exact h
    · exact (le_div_iff₀ hf).mpr (he f)

/-! ## B. Optimization and attainment -/

/-- Critical retained visibility at label budget `n`, with full visibility capped at one. -/
def criticalVisibility (n : ℕ) (A B C : HermitianMat Qubit ℂ) : ℝ :=
  sSup (parentMargin A B C '' parentSet n)

lemma margin_fit {G : Fin n → HermitianMat Qubit ℂ} (hg : G ∈ parentSet n)
    (ht : 0 ≤ t) (h : t ≤ parentMargin A B C G) :
    FitsLabels (t • A) (t • B) (t • C) n :=
  (fits_support ht).mpr ⟨G, hg, ((margin_iff G ht).mp h).2⟩

lemma optimal_parent (hn : 0 < n) (A B C : HermitianMat Qubit ℂ) :
    IsGreatest (parentMargin A B C '' parentSet n) (criticalVisibility n A B C) := by
  let S := Set.Icc (0 : ℝ) 1 ∩ {t : ℝ | FitsLabels (t • A) (t • B) (t • C) n}
  have hs : IsCompact S := isCompact_Icc.inter_right
    (fits_closed n (by fun_prop) (by fun_prop) (by fun_prop))
  have hm (G : Fin n → HermitianMat Qubit ℂ) (hg : G ∈ parentSet n) :
      parentMargin A B C G ∈ S := by
    have ht := margin_bounds A B C G
    exact ⟨ht, margin_fit hg ht.1 le_rfl⟩
  obtain ⟨G, hg⟩ := parent_nonempty hn
  obtain ⟨ht, hf⟩ := hs.sSup_mem ⟨_, hm G hg⟩
  obtain ⟨H, hh, he⟩ := (fits_support ht.1).mp hf
  have hl := (margin_iff H ht.1).mpr ⟨ht.2, he⟩
  have hx : IsGreatest (parentMargin A B C '' parentSet n) (parentMargin A B C H) := by
    refine ⟨⟨H, hh, rfl⟩, ?_⟩
    rintro _ ⟨K, hk, rfl⟩
    exact (le_csSup hs.bddAbove (hm K hk)).trans hl
  rwa [criticalVisibility, hx.csSup_eq]

lemma critical_bounds (hn : 0 < n) (A B C : HermitianMat Qubit ℂ) :
    criticalVisibility n A B C ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨G, _, he⟩ := (optimal_parent hn A B C).1
  rw [← he]
  exact margin_bounds A B C G

lemma label_visibility_iff (hn : 0 < n) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    FitsLabels (t • A) (t • B) (t • C) n ↔ t ≤ criticalVisibility n A B C := by
  have ho := optimal_parent hn A B C
  constructor
  · intro h
    obtain ⟨G, hg, he⟩ := (fits_support ht.1).mp h
    exact ((margin_iff G ht.1).mpr ⟨ht.2, he⟩).trans (ho.2 ⟨G, hg, rfl⟩)
  · intro h
    obtain ⟨G, hg, he⟩ := ho.1
    exact margin_fit hg ht.1 (h.trans_eq he.symm)

lemma visibility_mono {m : ℕ} (hm : 0 < m) (hn : m ≤ n) (A B C : HermitianMat Qubit ℂ) :
    criticalVisibility m A B C ≤ criticalVisibility n A B C := by
  have ht := critical_bounds hm A B C
  exact (label_visibility_iff (hm.trans_le hn) ht).mp
    (fitsLabels_mono ((label_visibility_iff hm ht).mpr le_rfl) hn)

/-! ## C. Critical white noise -/

/-- The minimum fraction replaced by white noise to permit at most four labels. -/
def collapseNoise (A B C : HermitianMat Qubit ℂ) : ℝ := 1 - criticalVisibility 4 A B C

lemma collapse_iff (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    FitsLabels ((1 - t) • A) ((1 - t) • B) ((1 - t) • C) 4 ↔ collapseNoise A B C ≤ t := by
  have hs : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  rw [label_visibility_iff (by decide : 0 < 4) hs, collapseNoise, sub_le_comm]

lemma collapse_least (A B C : HermitianMat Qubit ℂ) :
    IsLeast {t ∈ Set.Icc (0 : ℝ) 1 |
      FitsLabels ((1 - t) • A) ((1 - t) • B) ((1 - t) • C) 4} (collapseNoise A B C) := by
  have hb := critical_bounds (by decide : 0 < 4) A B C
  have ht : collapseNoise A B C ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr hb.2, sub_le_self _ hb.1⟩
  exact ⟨⟨ht, (collapse_iff ht).mpr le_rfl⟩, fun _ h => (collapse_iff h.1).mp h.2⟩

/-- After preliminary attenuation by `t`, all critical visibilities scale by its reciprocal
until they reach one. -/
lemma critical_rescale (hn : 0 < n) (A B C : HermitianMat Qubit ℂ)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    criticalVisibility n (t • A) (t • B) (t • C) = min 1 (criticalVisibility n A B C / t) := by
  have he (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      s ≤ criticalVisibility n (t • A) (t • B) (t • C) ↔
      s ≤ min 1 (criticalVisibility n A B C / t) := by
    have hm : s * t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hs.1 ht.1.le, (mul_le_of_le_one_right hs.1 ht.2).trans hs.2⟩
    rw [le_min_iff, and_iff_right hs.2, le_div_iff₀ ht.1, ← label_visibility_iff hn hs,
      ← label_visibility_iff hn hm, mul_smul, mul_smul, mul_smul]
  have ha : min 1 (criticalVisibility n A B C / t) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (div_nonneg (critical_bounds hn A B C).1 ht.1.le), min_le_left _ _⟩
  exact le_antisymm ((he _ (critical_bounds hn _ _ _)).mp le_rfl) ((he _ ha).mpr le_rfl)

/-- Exact additional noise fraction needed when the input is already noisy. -/
lemma collapse_rescale (A B C : HermitianMat Qubit ℂ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    collapseNoise (t • A) (t • B) (t • C) = max 0 ((collapseNoise A B C - (1 - t)) / t) := by
  rw [collapseNoise, collapseNoise, critical_rescale (by decide) A B C ht]
  rw [show 1 - criticalVisibility 4 A B C - (1 - t) = t - criticalVisibility 4 A B C by ring,
    sub_div, div_self ht.1.ne']
  rcases le_total 1 (criticalVisibility 4 A B C / t) with h | h
  · rw [min_eq_left h, sub_self, max_eq_left (sub_nonpos.mpr h)]
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]

end Steering
