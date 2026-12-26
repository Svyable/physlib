/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# The Simon short circuit in a plasma chamber

A conducting return path allows unequal radial losses while total charge balances.

## i. Overview

Consider a steady plasma with singly charged ions, electrons and two collecting surfaces.
The magnetic field runs between the end plates. Use integrated particle rates, so that
the side and end contributions can be added even when the collecting areas differ.
Equal total losses of both species express global ambipolarity.

We introduce a linear model of the return path. A voltage `V` reduces the free ion
side loss `i₀` by `a V` and increases the free electron side loss `e₀` by `b V`.
The excess end loss of electrons is `κ V`. All three response coefficients have units
of particle rate per volt. This last law is a modeling assumption. The results do not
derive the coefficients from sheath physics or describe spatial charge density.

## ii. Key results

- `SimonBalance.exists_nonneg` constructs a solution with nonnegative losses.
- `SimonBalance.side_eq_iff` characterizes equality of the radial losses.
- `SimonBalance.fraction_le_iff` gives the exact end response threshold for a specified gap.

## iii. Table of contents

- A. Global and radial charge balance
- B. A linear return path
- C. Identifying the wall response

## iv. References

* Y. Raitses, Magnetically-enhanced Plasma Sources for Materials Processing Applications,
  [slide 20](https://gss.pppl.gov/2025/Lecture_Raitses_FIN.pdf#page=20), for the distinction
  between global and local ambipolarity. [ref: raitses2025sources]
-/

@[expose] public section

namespace Plasma

/-!

## A. Global and radial charge balance

-/

/-- Ion and electron loss rates at the side wall and the combined end plates. -/
structure WallLoss where
  /-- Ion rate across the field. -/
  ionSide : ℝ
  /-- Electron rate across the field. -/
  electronSide : ℝ
  /-- Ion rate along the field. -/
  ionEnd : ℝ
  /-- Electron rate along the field. -/
  electronEnd : ℝ

/-- Equal total ion and electron losses from the chamber. -/
def WallLoss.GloballyAmbipolar (L : WallLoss) : Prop :=
  L.ionSide + L.ionEnd = L.electronSide + L.electronEnd

/-- A radial ion excess must return as an equal electron excess at the ends. -/
lemma WallLoss.globallyAmbipolar_iff (L : WallLoss) :
    L.GloballyAmbipolar ↔ L.ionSide - L.electronSide = L.electronEnd - L.ionEnd := by
  unfold GloballyAmbipolar
  constructor <;> intro h <;> linarith

/-!

## B. A linear return path

-/

/-- Steady global balance with linear side responses `a`, `b` and end response `κ`. -/
def SimonBalance (i₀ e₀ a b κ V : ℝ) (L : WallLoss) : Prop :=
  L.GloballyAmbipolar ∧ L.ionSide = i₀ - a * V ∧ L.electronSide = e₀ + b * V ∧
    L.electronEnd - L.ionEnd = κ * V

namespace SimonBalance

variable {i₀ e₀ a b κ V : ℝ} {L : WallLoss}

/-- The current returning through the ends balances the radial particle imbalance. -/
lemma side_gap_eq_response (h : SimonBalance i₀ e₀ a b κ V L) :
    L.ionSide - L.electronSide = κ * V :=
  (L.globallyAmbipolar_iff.mp h.1).trans h.2.2.2

/-- The total response times the voltage equals the free imbalance. -/
lemma voltage_balance (h : SimonBalance i₀ e₀ a b κ V L) :
    (a + b + κ) * V = i₀ - e₀ := by
  have he := h.side_gap_eq_response
  rw [h.2.1, h.2.2.1] at he
  linarith

/-- Passive responses and nonnegative free losses admit nonnegative rates at both surfaces. -/
lemma exists_nonneg (hi : 0 ≤ i₀) (he : 0 ≤ e₀) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hk : 0 ≤ κ) (hd : 0 < a + b + κ) :
    ∃ V L, SimonBalance i₀ e₀ a b κ V L ∧ 0 ≤ L.ionSide ∧ 0 ≤ L.electronSide ∧
      0 ≤ L.ionEnd ∧ 0 ≤ L.electronEnd := by
  let V := (i₀ - e₀) / (a + b + κ)
  have hv : (a + b + κ) * V = i₀ - e₀ := mul_div_cancel₀ _ hd.ne'
  have hend : max (κ * V) 0 - max (-(κ * V)) 0 = κ * V := by
    rcases le_total 0 (κ * V) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  refine ⟨V, ⟨i₀ - a * V, e₀ + b * V, max (-(κ * V)) 0, max (κ * V) 0⟩,
    ⟨?_, rfl, rfl, hend⟩, ?_, ?_, le_max_right _ _, le_max_right _ _⟩
  · apply (WallLoss.globallyAmbipolar_iff _).mpr
    dsimp only
    rw [hend]
    linarith only [hv]
  · dsimp only
    apply nonneg_of_mul_nonneg_right _ hd
    nlinarith only [congrArg (fun t => a * t) hv, mul_nonneg (add_nonneg hb hk) hi,
      mul_nonneg ha he]
  · dsimp only
    apply nonneg_of_mul_nonneg_right _ hd
    nlinarith only [congrArg (fun t => b * t) hv, mul_nonneg (add_nonneg ha hk) he,
      mul_nonneg hb hi]

/-- The fraction of the free imbalance left across the field is the end response share. -/
lemma side_gap (h : SimonBalance i₀ e₀ a b κ V L) (hd : 0 < a + b + κ) :
    L.ionSide - L.electronSide = κ * (i₀ - e₀) / (a + b + κ) := by
  rw [h.side_gap_eq_response, eq_div_iff hd.ne', ← h.voltage_balance]
  ring

/-- Radial ambipolarity requires zero wall response or equal free losses. -/
lemma side_eq_iff (h : SimonBalance i₀ e₀ a b κ V L) (hd : 0 < a + b + κ) :
    L.ionSide = L.electronSide ↔ κ = 0 ∨ i₀ = e₀ := by
  rw [← sub_eq_zero, h.side_gap hd, div_eq_zero_iff, or_iff_left hd.ne', mul_eq_zero,
    sub_eq_zero]

/-- Both totals are six, with five ions but only three electrons lost at the side. -/
lemma unequal_side_example :
    ∃ L : WallLoss, SimonBalance 6 2 1 1 2 1 L ∧ L.GloballyAmbipolar ∧
      L.ionSide + L.ionEnd = 6 ∧ L.ionSide = 5 ∧ L.electronSide = 3 := by
  refine ⟨⟨5, 3, 1, 3⟩, ?_⟩
  norm_num [SimonBalance, WallLoss.GloballyAmbipolar]

/-!

## C. Identifying the wall response

-/

/-- For an ion excess the measured gap reaches fraction `r` exactly at this threshold. -/
lemma fraction_le_iff (h : SimonBalance i₀ e₀ a b κ V L) (hd : 0 < a + b + κ)
    (hi : e₀ < i₀) (r : ℝ) :
    r * (i₀ - e₀) ≤ L.ionSide - L.electronSide ↔ r * (a + b) ≤ (1 - r) * κ := by
  rw [h.side_gap hd, le_div_iff₀ hd, mul_right_comm, mul_le_mul_iff_left₀ (sub_pos.mpr hi)]
  constructor <;> intro hr <;> linarith

/-- A nonzero free imbalance and positive side response allow recovery of the end response. -/
lemma end_response (h : SimonBalance i₀ e₀ a b κ V L) (hs : 0 < a + b)
    (hi : i₀ ≠ e₀) :
    κ = (a + b) * (L.ionSide - L.electronSide) /
      (i₀ - e₀ - (L.ionSide - L.electronSide)) := by
  have hv : V ≠ 0 := by
    intro hz
    exact hi (sub_eq_zero.mp (by rw [← h.voltage_balance, hz, mul_zero]))
  rw [h.side_gap_eq_response, ← h.voltage_balance,
    add_mul (a + b) κ V, add_sub_cancel_right, eq_div_iff (mul_ne_zero hs.ne' hv)]
  ring

end SimonBalance

end Plasma
