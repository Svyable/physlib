/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module


public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.BurnWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Sharp export ceiling at fixed plasma temperature

A funded equilibrium pays for the heater and the stated export from the same plant balance.

## i. Overview

The heater controller clips negative residual power to zero. A fixed point with
zero heater power can therefore coexist with an unpaid export request. We require
the raw plant ledger to cover the export, including at zero heating.

The spectrum is specified per unit temperature. Only the admitted current enters
direct conversion, while the full escape power enters the thermal budget. A layout
may leave all installed stages idle. The upper electrical limit uses that bypass
if direct recovery loses money. When the direct contribution is strictly positive,
the limiting voltage arrangement cannot attain the bound under strict transmission.

## ii. Key results

- `generation_above_iff` eliminates the collector layout from a strict target.
- `generation_ceiling_iff` characterizes attainment of the upper endpoint.
- `export_above_iff` reduces funded operation to two heat inequalities.

## iii. Table of contents

- A. Electrical generation
- B. Sharpness
- C. Funded operation

## iv. References

* The plant and plasma boundaries are those of `PlantBalance` and `PlasmaResponse`.
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.DirectConverter

variable {ι : Type*} [Fintype ι] (U I : ι → ℝ) (A : Plant) (k : ℕ)

/-!

## A. Electrical generation

-/

/-- Electrical output after plant loads, before heater consumption and export. -/
def generation (J T : ℝ) (s : Finset ℝ) : ℝ :=
  plantNet A U (fun i => T * I i) k
    (strictPower U (fun i => min T (saturationDrive I J) * I i) s)

/-- Output if all escaping power goes to the heat cycle. -/
def bypass (T : ℝ) : ℝ :=
  A.heat * sourceGain U I * T - demand A k 0

/-- Electrical value of direct recovery after current limitation and recirculation. -/
def recoveryWeight (I : ι → ℝ) (A : Plant) (J T : ℝ) : ℝ :=
  margin A * min T (saturationDrive I J)

/-- Least upper bound on electrical output before heater consumption. -/
def generationLimit (J T : ℝ) : ℝ :=
  bypass U I A k T + max 0 (recoveryWeight I A J T) * capacity U I k

variable (J T : ℝ)

lemma generation_eq (s : Finset ℝ) :
    generation U I A k J T s =
      bypass U I A k T + recoveryWeight I A J T * strictPower U I s := by
  have hg : ∑ i, U i * (T * I i) = T * sourceGain U I := by
    rw [sourceGain, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [generation, strictPower_scale_current, plantNet, hg, bypass, recoveryWeight,
    margin, demand]
  ring

lemma generation_bypass : generation U I A k J T ∅ = bypass U I A k T := by
  simp [generation_eq, strictPower, bias]

/-!

## B. Sharpness

-/

lemma generation_le_limit (hI : ∀ i, 0 ≤ I i) {s : Finset ℝ} (hs : s.card ≤ k) :
    generation U I A k J T s ≤ generationLimit U I A k J T := by
  rw [generation_eq, generationLimit]
  exact add_le_add le_rfl (mul_le_mul (le_max_right _ _)
    (strictPower_le_capacity U I k hI hs) (strictPower_nonneg s U I hI) (le_max_left _ _))

/-- Even for strict transmission every strictly smaller target can be exceeded. -/
lemma generation_above_iff (hI : ∀ i, 0 ≤ I i) (X : ℝ) :
    (∃ s : Finset ℝ, s.card ≤ k ∧ X < generation U I A k J T s) ↔
      X < generationLimit U I A k J T := by
  constructor
  · rintro ⟨s, hs, hx⟩
    exact hx.trans_le (generation_le_limit U I A k J T hI hs)
  intro h
  by_cases hw : 0 < recoveryWeight I A J T
  · rw [generationLimit, max_eq_right hw.le, ← sub_lt_iff_lt_add'] at h
    obtain ⟨s, hs, hx⟩ := exists_strict_above U I k hI ((div_lt_iff₀' hw).mpr h)
    exact ⟨s, hs, by rw [generation_eq, ← sub_lt_iff_lt_add']; exact (div_lt_iff₀' hw).mp hx⟩
  · rw [generationLimit, max_eq_left (not_lt.mp hw), zero_mul, add_zero] at h
    exact ⟨∅, by simp, by rwa [generation_bypass]⟩

/-- The limiting output is attainable precisely when bypass is optimal. -/
lemma generation_ceiling_iff (hI : ∀ i, 0 ≤ I i) :
    (∃ s : Finset ℝ, s.card ≤ k ∧ generation U I A k J T s = generationLimit U I A k J T) ↔
      generationLimit U I A k J T = bypass U I A k T := by
  constructor
  · rintro ⟨s, hs, he⟩
    rw [generation_eq] at he
    rcases (strictPower_nonneg s U I hI).eq_or_lt with hz | hp
    · rw [← hz, mul_zero, add_zero] at he
      exact he.symm
    by_cases hw : 0 < recoveryWeight I A J T
    · have hlt := mul_lt_mul_of_pos_left (strictPower_lt_capacity s U I hI hs hp) hw
      rw [generationLimit, max_eq_right hw.le] at he
      linarith
    · rw [generationLimit, max_eq_left (not_lt.mp hw), zero_mul, add_zero]
  · intro h
    exact ⟨∅, by simp, (generation_bypass U I A k J T).trans h.symm⟩

/-!

## C. Funded operation

-/

variable (B : Burn) (dt : ℝ)

/-- A fixed point with all requested export backed by actual electrical output.
The heater may be off if deposited fusion alone balances the plasma. -/
def Funded (s : Finset ℝ) (E P : ℝ) : Prop :=
  E ≤ generation U I A k J T s ∧ plasmaCycle B U I A k s J E dt (T, P) = (T, P)

/-- Some strict layout and some funded steady export exceeding X. -/
def ExportsAbove (X : ℝ) : Prop :=
  ∃ s : Finset ℝ, s.card ≤ k ∧ ∃ E P, X < E ∧ Funded U I A k J T B dt s E P

lemma funded_iff (hc : 0 < B.capacity) (hd : 0 < dt) (s : Finset ℝ) (E P : ℝ) :
    Funded U I A k J T B dt s E P ↔ E ≤ generation U I A k J T s ∧
      cooling B (sourceGain U I) T = P ∧ B.efficiency * (generation U I A k J T s - E) = P := by
  rw [Funded, plasmaCycle_eq B U I A k s J E dt hc, thermal_fixed_iff _ _ (div_pos hd hc)]
  apply and_congr_right
  intro h
  have he : heaterCycle U I A k s J E T = generation U I A k J T s - E :=
    max_eq_right (sub_nonneg.mpr h)
  rw [heaterCycle_eq] at he
  rw [he]

/-- A negative heat requirement cannot be met by the heater. At zero requirement
the ledger condition still enforces the full cost of export. -/
lemma export_above_iff (hI : ∀ i, 0 ≤ I i) (hc : 0 < B.capacity) (hd : 0 < dt)
    (he : 0 < B.efficiency) (X : ℝ) :
    ExportsAbove U I A k J T B dt X ↔ 0 ≤ cooling B (sourceGain U I) T ∧
      cooling B (sourceGain U I) T < B.efficiency * (generationLimit U I A k J T - X) := by
  let D := cooling B (sourceGain U I) T
  rw [← div_lt_iff₀' he, lt_sub_iff_add_lt, ← generation_above_iff U I A k J T hI]
  constructor
  · rintro ⟨s, hs, E, P, hE, hfix⟩
    obtain ⟨hg, hP, hbal⟩ := (funded_iff U I A k J T B dt hc hd s E P).mp hfix
    rw [hP, ← hbal, mul_div_cancel_left₀ _ he.ne']
    exact ⟨mul_nonneg he.le (sub_nonneg.mpr hg), s, hs, by linarith⟩
  · rintro ⟨hD, s, hs, h⟩
    refine ⟨s, hs, generation U I A k J T s - D / B.efficiency, D, by unfold D; linarith,
      (funded_iff U I A k J T B dt hc hd _ _ _).mpr ?_⟩
    exact ⟨sub_le_self _ (div_nonneg hD he.le), rfl, by
      rw [sub_sub_cancel, mul_div_cancel₀ _ he.ne']⟩

end ClassicalMechanics.DirectConverter
