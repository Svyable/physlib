/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module


public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.CollectorCount

/-!

# Global Lawson threshold

Optimizing over all positive temperatures, stage counts and voltage sets reduces
to a scalar infimum over viable temperatures.

## i. Overview

Fix density, spectrum, current ceiling, plant and export target. For each
temperature use the finite generation envelope and divide stored energy per
unit density by the resulting allowance. Ignore temperatures where the
allowance is nonpositive or generation cannot exceed the target before heating.

The infimum of these thresholds is the greatest lower bound for actual
funded operation. Every product above that bound permits some smaller product
with a real layout. The bound itself is never feasible because export must
strictly exceed the target. The feasible set need not be an interval.

No continuity assumption is needed for this reduction. If a compact set of
viable temperatures contains a design at least as good as all temperatures
outside it, continuous reactivity ensures a minimizing temperature in the set.
Use a plant with zero independent generation for plasma-only operation.

## ii. Key results

- `global_lawson_isGLB` eliminates all design variables from the lower bound.
- `below_budget_iff` is the sharp test for existence under a product budget.
- `global_no_least` rules out a smallest operating product.
- `compact_lawson_optimum` gives a temperature and a finite optimal count.

## iii. Table of contents

- A. Viability
- B. Global reduction
- C. Temperature optimization

## iv. References

* The density and residual confinement conventions are those of `Lawson`.
  The voltage and count optimizations use `ExportCeiling` and `CollectorCount`.
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.DirectConverter

open Set

variable {ι : Type*} [Fintype ι] (U I : ι → ℝ) (A : Plant) (J : ℝ) (B : Burn)
  (X n dt : ℝ)

/-!

## A. Viability

-/

/-- Sign conditions for the reduction, at fixed density and cycle duration. -/
structure LawsonInputs : Prop where
  /-- Stopping voltages are nonnegative. -/
  voltage : ∀ i, 0 ≤ U i
  /-- Currents per unit temperature are nonnegative. -/
  current : ∀ i, 0 ≤ I i
  /-- Idle stages cannot create power. -/
  stages : 0 ≤ A.stageLoad
  /-- Density. -/
  density : 0 < n
  /-- Unit density heat capacity. -/
  heat : 0 < B.capacity
  /-- Heater efficiency. -/
  efficiency : 0 < B.efficiency
  /-- Sampling duration. -/
  duration : 0 < dt

/-- Operating products over all positive burn temperatures and installed counts. -/
def globalProducts : Set ℝ :=
  {z | ∃ T : ℝ, 0 < T ∧ ∃ k, z ∈ exportProducts B U I A k J n T dt X}

/-- Temperatures where both electrical output and thermal allowance suffice. -/
def viableTemperatures : Set ℝ :=
  {T | 0 < T ∧ X < generationEnvelope U I A J T ∧ 0 < bestAllowance U I A J B X n T}

/-- Limiting confinement product, physically interpreted on viable temperatures. -/
def lawsonThreshold (T : ℝ) : ℝ :=
  B.capacity * T / bestAllowance U I A J B X n T

/-- Global lower threshold when viable temperatures exist. -/
def globalThreshold : ℝ :=
  sInf (lawsonThreshold U I A J B X n '' viableTemperatures U I A J B X n)

variable {U I A B n dt} (h : LawsonInputs U I A B n dt) {T z : ℝ}

include h in
lemma viable_count (ht : T ∈ viableTemperatures U I A J B X n) :
    ∃ k ≤ (activeLevels U I).card, IsGLB (exportProducts B U I A k J n T dt X)
      (lawsonThreshold U I A J B X n T) := by
  obtain ⟨k, hk, he⟩ := envelope_count U I A J T
  obtain ⟨hp, hg, hq⟩ := ht
  unfold bestAllowance at hq
  rw [he] at hg hq
  refine ⟨k, hk, ?_⟩
  rw [lawsonThreshold, bestAllowance, he]
  exact lawson_isGLB B U I A k J h.current h.density hp h.heat h.efficiency h.duration X hq hg

include h in
lemma funded_threshold (ht : 0 < T) {k : ℕ} (hz : z ∈ exportProducts B U I A k J n T dt X) :
    T ∈ viableTemperatures U I A J B X n ∧ lawsonThreshold U I A J B X n T < z := by
  have hall : z ∈ {p | ∃ j, p ∈ exportProducts B U I A j J n T dt X} := ⟨k, hz⟩
  rw [count_products_eq U I A J B X h.voltage h.current h.stages h.density ht
    h.heat h.efficiency h.duration] at hall
  have hy := ((exportProducts_nonempty_iff B U I A k J h.current h.density ht h.heat
    h.efficiency h.duration X).mp ⟨z, hz⟩).2
  exact ⟨⟨ht, hy.trans_le (generation_le_envelope U I A J h.voltage h.current h.stages k T),
    hall.1⟩, hall.2.1⟩

/-!

## B. Global reduction

-/

include h in
lemma global_bounds (b : ℝ) :
    b ∈ lowerBounds (globalProducts U I A J B X n dt) ↔
      b ∈ lowerBounds (lawsonThreshold U I A J B X n '' viableTemperatures U I A J B X n) := by
  constructor
  · rintro hb _ ⟨t, ht, rfl⟩
    obtain ⟨k, _, hk⟩ := viable_count J X h ht
    exact hk.2 (fun _ hz => hb ⟨t, ht.1, k, hz⟩)
  · rintro hb _ ⟨t, ht, k, hz⟩
    obtain ⟨hv, hlt⟩ := funded_threshold J X h ht hz
    exact (hb ⟨t, hv, rfl⟩).trans hlt.le

lemma threshold_nonneg (hc : 0 < B.capacity) :
    BddBelow (lawsonThreshold U I A J B X n '' viableTemperatures U I A J B X n) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact (div_pos (mul_pos hc ht.1) ht.2.2).le

include h in
lemma global_lawson_isGLB (hv : (viableTemperatures U I A J B X n).Nonempty) :
    IsGLB (globalProducts U I A J B X n dt) (globalThreshold U I A J B X n) := by
  have hi := isGLB_csInf (hv.image (lawsonThreshold U I A J B X n))
    (threshold_nonneg J X h.heat)
  exact ⟨(global_bounds J X h _).mpr hi.1, fun b hb => hi.2 ((global_bounds J X h b).mp hb)⟩

include h in
lemma global_strict (hz : z ∈ globalProducts U I A J B X n dt) :
    globalThreshold U I A J B X n < z := by
  obtain ⟨t, ht, k, hp⟩ := hz
  obtain ⟨hv, hl⟩ := funded_threshold J X h ht hp
  exact (csInf_le (threshold_nonneg J X h.heat) ⟨t, hv, rfl⟩).trans_lt hl

include h in
/-- A budget can be met precisely when it strictly exceeds the global threshold.
A witness can always use at most one stage per active level. -/
lemma below_budget_iff (hv : (viableTemperatures U I A J B X n).Nonempty) (b : ℝ) :
    (∃ T : ℝ, 0 < T ∧ ∃ k ≤ (activeLevels U I).card, ∃ z ∈ exportProducts B U I A k J n T dt X,
      z ≤ b) ↔ globalThreshold U I A J B X n < b := by
  constructor
  · rintro ⟨t, ht, k, _, p, hp, hb⟩
    exact (global_strict J X h ⟨t, ht, k, hp⟩).trans_le hb
  · intro hb
    obtain ⟨_, ⟨t, ht, rfl⟩, _, hlt⟩ := (isGLB_csInf
      (hv.image (lawsonThreshold U I A J B X n)) (threshold_nonneg J X h.heat)).exists_between hb
    obtain ⟨k, hk, hglb⟩ := viable_count J X h ht
    obtain ⟨p, hp, _, hp'⟩ := hglb.exists_between hlt
    exact ⟨t, ht.1, k, hk, p, hp, hp'.le⟩

include h in
lemma global_no_least (z : ℝ) : ¬ IsLeast (globalProducts U I A J B X n dt) z := by
  intro hz
  obtain ⟨t, ht, k, hp⟩ := hz.1
  have hv := (funded_threshold J X h ht hp).1
  exact (global_strict J X h hz.1).ne ((global_lawson_isGLB J X h ⟨t, hv⟩).unique hz.isGLB)

/-!

## C. Temperature optimization

-/

lemma threshold_continuous {K : Set ℝ} (hv : K ⊆ viableTemperatures U I A J B X n)
    (hr : ContinuousOn B.reactivity K) :
    ContinuousOn (lawsonThreshold U I A J B X n) K := by
  have hs : ContinuousOn (burnSurplus B (sourceGain U I) n) K :=
    ((hr.const_mul _).sub (continuousOn_id.sqrt.const_mul _)).sub
      ((continuousOn_id.const_mul _).div_const _)
  have ha : ContinuousOn (bestAllowance U I A J B X n) K :=
    hs.add ((((envelope_continuous U I A J).continuousOn.sub continuousOn_const).const_mul
      B.efficiency).div_const _)
  exact (continuousOn_id.const_mul _).div ha (fun _ ht => (hv ht).2.2.ne')

include h in
/-- A compact search with a certified bound on the omitted temperatures yields
an optimal temperature and count, even if the optimal voltages are limiting. -/
lemma compact_lawson_optimum {K : Set ℝ} (hk : IsCompact K)
    (hv : K ⊆ viableTemperatures U I A J B X n) (hr : ContinuousOn B.reactivity K)
    {t : ℝ} (ht : t ∈ K) (hout : ∀ x ∈ viableTemperatures U I A J B X n, x ∉ K →
      lawsonThreshold U I A J B X n t ≤ lawsonThreshold U I A J B X n x) :
    ∃ y ∈ K, ∃ k ≤ (activeLevels U I).card,
      IsGLB (exportProducts B U I A k J n y dt X) (globalThreshold U I A J B X n) ∧
      lawsonThreshold U I A J B X n y = globalThreshold U I A J B X n := by
  obtain ⟨y, hy, hm⟩ := hk.exists_isMinOn ⟨t, ht⟩ (threshold_continuous J X hv hr)
  obtain ⟨k, hk', hg⟩ := viable_count J X h (hv hy)
  have he : lawsonThreshold U I A J B X n y = globalThreshold U I A J B X n := by
    apply le_antisymm
    · apply le_csInf ((show (viableTemperatures U I A J B X n).Nonempty from
        ⟨y, hv hy⟩).image _)
      rintro _ ⟨x, hx, rfl⟩
      by_cases hmem : x ∈ K
      · exact isMinOn_iff.mp hm x hmem
      · exact (isMinOn_iff.mp hm t ht).trans (hout x hx hmem)
    · exact csInf_le (threshold_nonneg J X h.heat) ⟨y, hv hy, rfl⟩
  exact ⟨y, hy, k, hk', he ▸ hg, he⟩

end ClassicalMechanics.DirectConverter
