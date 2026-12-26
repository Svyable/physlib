/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.OperatingStability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Stable operation without external electrical supply

A finite collector search and an extraction current limit decide whether a stable drive exists.

## i. Overview

The ignition drive cannot be stable because arbitrarily small downward perturbations
reach zero. Thus a stable positive point requires strict surplus at the saturation
drive. At equality a fixed point exists for a fixed layout but is unstable.

The design criterion uses the inclusive capacity of the multistage collector. A strict
layout can come arbitrarily close to that capacity. Strict surplus therefore yields an
actual layout with a stable positive heater drive. This criterion allows independent
generation in the general balance. The planar specialization sets it to zero.

The only feedback state is electrical heater power. A source gain larger than one
presupposes energy released by the plasma, for example from fuel. Existence of a
suitable source spectrum and a means of starting the heater are separate questions.

## ii. Key results

- `stable_step_iff` classifies all stable positive operating points for a fixed layout.
- `stable_design_iff` eliminates the unknown voltages and drive from the existence test.
- `planar_supply_iff` gives the test in terms of the extraction gap and electrical loads.

## iii. Table of contents

- A. Stability at a fixed layout
- B. Choosing voltages
- C. Planar extraction without independent generation

## iv. References

* P. Yeates, J. T. Costello and E. T. Kennedy, The DCU laser ion source, equation (5).
  [ref: yeates_2010_ion_source]
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.DirectConverter

open Filter Topology

/-!

## A. Stability at a fixed layout

-/

/-- Positive fixed point with Lyapunov stability and local attraction. -/
def StableRun (F : ℝ → ℝ) (x : ℝ) : Prop :=
  0 < x ∧ F x = x ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℝ, |y - x| < δ →
    (∀ n : ℕ, |F^[n] y - x| < ε) ∧ Tendsto (fun n : ℕ => F^[n] y) atTop (𝓝 x)

variable {a b S L x : ℝ}

/-- Every neighborhood of ignition contains a positive initial drive that shuts down.
This also excludes stability at the critical load. -/
lemma ignition_unstable (hS : 0 < S) (hL : 0 < L) (h : L ≤ (a + b - 1) * S) :
    ¬ StableRun (heaterStep a b S L) (ignition a b L) := by
  rintro ⟨hi, _, hs⟩
  obtain ⟨δ, hd, hδ⟩ := hs _ hi
  obtain ⟨y, hy, hyi⟩ := exists_between
    (max_lt hi (sub_lt_self (ignition a b L) hd))
  obtain ⟨hy₀, hclose⟩ := max_lt_iff.mp hy
  obtain ⟨n, hn⟩ := below_ignition hS hL h hy₀.le hyi
  have hf := (hδ y (abs_lt.mpr ⟨by linarith, by linarith⟩)).1 n
  rw [hn, zero_sub, abs_neg, abs_of_pos hi] at hf
  exact (lt_irrefl _ hf)

/-- Strict surplus is necessary and sufficient. The upper drive is then the unique
stable positive fixed point. -/
lemma stable_step_iff (ha : 0 ≤ a) (ha1 : a < 1) (hS : 0 < S) (hL : 0 < L) :
    StableRun (heaterStep a b S L) x ↔ L < (a + b - 1) * S ∧ x = operating a b S L := by
  constructor
  · intro hs
    obtain ⟨h, hx⟩ := (running_iff ha1 hS hL).mp ⟨hs.1, hs.2.1⟩
    have hn : x ≠ ignition a b L := fun he => ignition_unstable hS hL h (he ▸ hs)
    have ho := hx.resolve_left hn
    refine ⟨h.lt_of_ne ?_, ho⟩
    intro he
    obtain ⟨hi, hu⟩ := critical_drives ha1 hS hL he
    exact hn (ho.trans (hu.trans hi.symm))
  · rintro ⟨h, rfl⟩
    obtain ⟨hp, hf⟩ := operating_running ha1 hS h.le
    exact ⟨hp, hf, operating_stable ha ha1 hS h⟩

/-!

## B. Choosing voltages

-/

variable {ι : Type*} [Fintype ι] (U I : ι → ℝ) (A : Plant) (k : ℕ)

/-- Even when capacity is unattainable, strict surplus survives passage from
the finite optimum to a feasible voltage set. -/
lemma surplus_layout_iff (hI : ∀ i, 0 ≤ I i) (hm : 0 < margin A) (hS : 0 < S) :
    (∃ s : Finset ℝ, s.card ≤ k ∧ L < (a + margin A * strictPower U I s - 1) * S) ↔
      L < (a + margin A * capacity U I k - 1) * S := by
  constructor
  · rintro ⟨s, hs, h⟩
    have hb := mul_le_mul_of_nonneg_left (strictPower_le_capacity U I k hI hs) hm.le
    exact h.trans_le (mul_le_mul_of_nonneg_right
      (sub_le_sub_right (add_le_add_right hb a) _) hS.le)
  · intro h
    have hd := mul_pos hm hS
    have ht : (L - (a - 1) * S) / (margin A * S) < capacity U I k :=
      (div_lt_iff₀ hd).mpr (by linarith)
    obtain ⟨s, hs, hp⟩ := exists_strict_above U I k hI ht
    exact ⟨s, hs, by linarith [(div_lt_iff₀ hd).mp hp]⟩

/-- Exact finite design test for an installed stage count and a target export E.
The saturation drive uses total incident current per unit of heater power. -/
lemma stable_design_iff {J E : ℝ} (hI : ∀ i, 0 ≤ I i) (ht : 0 < ∑ i, I i)
    (hJ : 0 < J) (hm : 0 < margin A) (ha : 0 ≤ A.heat * sourceGain U I)
    (ha1 : A.heat * sourceGain U I < 1) (hL : 0 < demand A k E) :
    (∃ s : Finset ℝ, s.card ≤ k ∧ ∃ x, StableRun (heaterCycle U I A k s J E) x) ↔
      demand A k E * (∑ i, I i) <
        (A.heat * sourceGain U I + margin A * capacity U I k - 1) * J := by
  have hS : 0 < saturationDrive I J := div_pos hJ ht
  rw [← lt_div_iff₀ ht, mul_div_assoc, ← saturationDrive,
    ← surplus_layout_iff U I A k hI hm hS]
  constructor
  · rintro ⟨s, hs, x, hx⟩
    rw [heaterCycle_eq] at hx
    exact ⟨s, hs, ((stable_step_iff ha ha1 hS hL).mp hx).1⟩
  · rintro ⟨s, hs, h⟩
    refine ⟨s, hs, ?_⟩
    rw [heaterCycle_eq]
    exact ⟨_, (stable_step_iff ha ha1 hS hL).mpr ⟨h, rfl⟩⟩

/-!

## C. Planar extraction without independent generation

-/

/-- With no independent electricity the full fixed, stage and export demand must
be paid from the plasma response. The right hand side contains only design inputs. -/
lemma planar_supply_iff {K V d E : ℝ} (hK : 0 < K) (hV : 0 < V) (hd : 0 < d)
    (hI : ∀ i, 0 ≤ I i) (ht : 0 < ∑ i, I i) (hA : A.other = 0)
    (hm : 0 < margin A) (ha : 0 ≤ A.heat * sourceGain U I)
    (ha1 : A.heat * sourceGain U I < 1) (hL : 0 < A.fixedLoad + k * A.stageLoad + E) :
    (∃ s : Finset ℝ, s.card ≤ k ∧
      ∃ x, StableRun (heaterCycle U I A k s (planarLimit K V d) E) x) ↔
    (A.fixedLoad + k * A.stageLoad + E) * (∑ i, I i) * d ^ 2 <
      (A.heat * sourceGain U I + margin A * capacity U I k - 1) * (K * V * Real.sqrt V) := by
  have hl : 0 < demand A k E := by simpa [demand, hA] using hL
  rw [stable_design_iff U I A k hI ht (planarLimit_pos hK hV hd) hm ha ha1 hl,
    demand, hA, sub_zero, planarLimit, ← mul_div_assoc, lt_div_iff₀ (pow_pos hd 2)]

end ClassicalMechanics.DirectConverter
