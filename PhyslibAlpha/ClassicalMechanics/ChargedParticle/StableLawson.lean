/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module


public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.Lawson
import Mathlib.Tactic.Linarith

/-!

# A stable Lawson interval under a uniform cooling margin

The same export test applies to locally stable operation when the feedback slopes allow it.

## i. Overview

At the chosen temperature, retain a productive layout or bypass one with
negative direct return. In the latter case, give the saving to export so that
the same deposited heating remains available. Bound the feedback of every
retained layout by the finite collector capacity. In a temperature window
above saturation only the heat cycle contributes to the incremental return.

If the net cooling slope exceeds this bound and the sampling step resolves
the largest cooling slope, a funded equilibrium can be chosen stable against
joint temperature and heater perturbations. These are sufficient hypotheses
on the particular operating point. The conclusion does not infer instability
when a slope condition fails.

## ii. Key results

- `select_productive` removes an adverse direct contribution without changing heating.
- `stable_exports_iff` transfers the electrical test to two-state stability.
- `stable_lawson_iff` characterizes stable export at a given density and temperature.

## iii. Table of contents

- A. Bypass selection
- B. A uniform slope bound
- C. Stable export

## iv. References

* The feedback estimates are from `CoupledStability` and `BurnWindow`.
  The density scaling and confinement convention are those of `Lawson`.
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.DirectConverter

open Set

variable {ι : Type*} [Fintype ι] (U I : ι → ℝ) (A : Plant) (k : ℕ) (B : Burn)
  {J T dt l u m M X : ℝ}

/-!

## A. Bypass selection

-/

/-- A layout with a negative direct contribution can be replaced by bypass,
exporting the saving while keeping the same fixed point. -/
lemma select_productive (hc : 0 < B.capacity) (hd : 0 < dt)
    (ht : 0 ≤ min T (saturationDrive I J)) (h : ExportsAbove U I A k J T B dt X) :
    ∃ s : Finset ℝ, s.card ≤ k ∧ 0 ≤ margin A * strictPower U I s ∧
      ∃ E P, X < E ∧ Funded U I A k J T B dt s E P := by
  obtain ⟨s, hs, E, P, hx, he⟩ := h
  by_cases hp : 0 ≤ margin A * strictPower U I s
  · exact ⟨s, hs, hp, E, P, hx, he⟩
  have hg : generation U I A k J T s ≤ generation U I A k J T ∅ := by
    rw [generation_bypass, generation_eq, recoveryWeight, mul_right_comm]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (not_le.mp hp).le ht)
  obtain ⟨hE, hP, hb⟩ := (funded_iff U I A k J T B dt hc hd s E P).mp he
  let E' := generation U I A k J T ∅ - generation U I A k J T s + E
  have hdiff : generation U I A k J T ∅ - E' = generation U I A k J T s - E := by
    unfold E'
    linarith
  refine ⟨∅, by simp, by simp [strictPower, bias], E', P, by unfold E'; linarith,
    (funded_iff U I A k J T B dt hc hd _ _ _).mpr ?_⟩
  exact ⟨by linarith, hP, by rwa [hdiff]⟩

/-!

## B. A uniform slope bound

-/

/-- Upper bound for incremental electrical power for layouts retained after bypass. -/
def electricalSlope (J l : ℝ) : ℝ :=
  returnSlope (A.heat * sourceGain U I) (max 0 (margin A) * capacity U I k)
    (saturationDrive I J) l

lemma layout_slope_le (hI : ∀ i, 0 ≤ I i) {s : Finset ℝ} (hs : s.card ≤ k) :
    returnSlope (A.heat * sourceGain U I) (margin A * strictPower U I s)
      (saturationDrive I J) l ≤ electricalSlope U I A k J l := by
  unfold electricalSlope returnSlope
  split
  · exact le_rfl
  · exact add_le_add le_rfl (mul_le_mul (le_max_right _ _)
      (strictPower_le_capacity U I k hI hs) (strictPower_nonneg s U I hI) (le_max_left _ _))

/-- The cooling margin is independent of the selected productive layout. -/
lemma funded_stable (hI : ∀ i, 0 ≤ I i) (hc : 0 < B.capacity) (hd : 0 < dt)
    (he : 0 < B.efficiency) (ha : 0 ≤ A.heat * sourceGain U I)
    (ht : T ∈ Ioo l u) (hD : SlopeBand (cooling B (sourceGain U I)) l u m M)
    (hgap : B.efficiency * electricalSlope U I A k J l < m) (hstep : dt / B.capacity * M ≤ 1)
    {s : Finset ℝ} (hs : s.card ≤ k) (hp : 0 ≤ margin A * strictPower U I s)
    {E P : ℝ} (h : Funded U I A k J T B dt s E P) :
    CoupledStable (plasmaCycle B U I A k s J E dt) (T, P) := by
  have hfix := h.2
  rw [plasmaCycle_eq B U I A k s J E dt hc] at hfix ⊢
  have hh := div_pos hd hc
  obtain ⟨h₁, h₂⟩ := (thermal_fixed_iff _ _ hh T P).mp hfix
  have hsmall := (mul_le_mul_of_nonneg_left
    (layout_slope_le U I A k (J := J) (l := l) hI hs) he.le).trans_lt hgap
  refine thermal_stable hD ?_ ht h₁ h₂ ?_ hsmall hh hstep
  · intro x hx
    rw [← mul_sub, abs_mul, abs_of_pos he, mul_assoc]
    exact mul_le_mul_of_nonneg_left (return_bound ha hp hx.1 ht.1.le _ _) he.le
  · apply mul_nonneg he.le
    unfold returnSlope
    split
    · exact ha
    · exact add_nonneg ha hp

/-!

## C. Stable export

-/

/-- An attainable export exceeding X, with a funded and stable two-state equilibrium. -/
def StableExportsAbove (J T dt X : ℝ) : Prop :=
  ∃ s : Finset ℝ, s.card ≤ k ∧ ∃ E P, X < E ∧ E ≤ generation U I A k J T s ∧
    CoupledStable (plasmaCycle B U I A k s J E dt) (T, P)

lemma stable_exports_iff (hI : ∀ i, 0 ≤ I i) (hc : 0 < B.capacity) (hd : 0 < dt)
    (he : 0 < B.efficiency) (ha : 0 ≤ A.heat * sourceGain U I)
    (ht : T ∈ Ioo l u) (had : 0 ≤ min T (saturationDrive I J))
    (hD : SlopeBand (cooling B (sourceGain U I)) l u m M)
    (hgap : B.efficiency * electricalSlope U I A k J l < m) (hstep : dt / B.capacity * M ≤ 1) :
    StableExportsAbove U I A k B J T dt X ↔ ExportsAbove U I A k J T B dt X := by
  constructor
  · rintro ⟨s, hs, E, P, hx, hf, hst⟩
    exact ⟨s, hs, E, P, hx, hf, hst.1⟩
  · intro h
    obtain ⟨s, hs, hp, E, P, hx, hf⟩ := select_productive U I A k B hc hd had h
    exact ⟨s, hs, E, P, hx, hf.1,
      funded_stable U I A k B hI hc hd he ha ht hD hgap hstep hs hp hf⟩

/-- Under a uniform incremental margin, stability does not tighten the Lawson test.
The plant may be set to `plasmaSupply A` to remove independent generation. -/
lemma stable_lawson_iff {n : ℝ} (hI : ∀ i, 0 ≤ I i) (hn : 0 < n) (hc : 0 < B.capacity)
    (hτ : 0 < B.confinement) (hd : 0 < dt) (he : 0 < B.efficiency)
    (ha : 0 ≤ A.heat * sourceGain U I) (hl : 0 < l) (ht : T ∈ Ioo l u)
    (had : 0 ≤ min T (saturationDrive I J)) (hr : 0 ≤ B.radiation) (hf : 0 ≤ B.fuel)
    (hb : SlopeBand B.reactivity l u m M)
    (hgap : B.efficiency * electricalSlope U I A k J l <
      coolingSlope (densityBurn B n) (sourceGain U I) u M)
    (hstep : dt / (n * B.capacity) * coolingSlope (densityBurn B n) (sourceGain U I) l m ≤ 1) :
    StableExportsAbove U I A k (densityBurn B n) J T dt X ↔
    LawsonBand (B.capacity * T) (burnSurplus B (sourceGain U I) n T)
      (lawsonAllowance B (sourceGain U I) n T (generationLimit U I A k J T) X)
      (n * B.confinement) := by
  have hD := cooling_band (densityBurn B n) (sourceGain U I) hl
    (mul_nonneg (sq_nonneg n) hr) (mul_nonneg (sq_nonneg n) hf) hb
  exact (stable_exports_iff U I A k (densityBurn B n) hI (mul_pos hn hc) hd he ha ht had
    hD hgap hstep).trans (lawson_iff B U I A k J hI hn (hl.trans ht.1) hc hτ he hd X)

end ClassicalMechanics.DirectConverter
