/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module


public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.Lawson
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Space charge and recirculation thresholds for export

The same electrical shortfall determines the minimum current and maximum internal draw.

## i. Overview

Divide the deposited heat requirement by heater efficiency and reserve the target
export. Subtract what the plant can generate from thermal recovery alone.
The resulting shortfall may be negative, in which case bypass suffices.

With a useful direct margin and positive capacity, divide the shortfall by their
product to obtain a required temperature scale. Both the available spectrum and
the space-charge channel must strictly exceed it. An increase in extraction voltage
cannot remove a shortage of incident power. A separate inversion at fixed current
gives the strict ceiling on recirculation. The tests use the actual burn parameters
at the selected density, for example `densityBurn B n`.

## ii. Key results

- `current_threshold_iff` separates constraints on temperature and current.
- `planar_gap_iff` specializes the test to the planar extraction law.
- `recirculation_iff` includes the case where it is better to idle the collectors.

## iii. Table of contents

- A. Electrical shortfall
- B. Current and gap thresholds
- C. Internal consumption

## iv. References

* P. Yeates, J. T. Costello and E. T. Kennedy, The DCU laser ion source,
  equation (5). [ref: yeates_2010_ion_source] The planar law is an input to `SpaceCharge`.
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.DirectConverter

variable {ι : Type*} [Fintype ι] (U I : ι → ℝ) (A : Plant) (k : ℕ) (B : Burn)
  {J T dt : ℝ} (X : ℝ)

/-!

## A. Electrical shortfall

-/

/-- Extra power needed beyond thermal bypass to pay the heater and reach target X. -/
def shortfall (T : ℝ) : ℝ :=
  cooling B (sourceGain U I) T / B.efficiency + X - bypass U I A k T

/-- Export succeeds by bypass or by covering the shortfall with direct recovery. -/
lemma shortfall_iff (hI : ∀ i, 0 ≤ I i) (hc : 0 < B.capacity) (hd : 0 < dt)
    (he : 0 < B.efficiency) :
    ExportsAbove U I A k J T B dt X ↔ 0 ≤ cooling B (sourceGain U I) T ∧
      (shortfall U I A k B X T < 0 ∨ shortfall U I A k B X T <
        margin A * (min T (saturationDrive I J) * capacity U I k)) := by
  rw [export_above_iff U I A k J T B dt hI hc hd he X, ← div_lt_iff₀' he,
    lt_sub_iff_add_lt, generationLimit, ← sub_lt_iff_lt_add', recoveryWeight,
    max_mul_of_nonneg _ _ (capacity_nonneg U I k hI), zero_mul, mul_assoc, lt_max_iff,
    shortfall]

/-!

## B. Current and gap thresholds

-/

/-- Threshold in temperature units when margin and collector capacity are positive. -/
def requiredScale (T : ℝ) : ℝ :=
  shortfall U I A k B X T / (margin A * capacity U I k)

lemma current_threshold_iff (hI : ∀ i, 0 ≤ I i) (ht : 0 < ∑ i, I i)
    (hc : 0 < B.capacity) (hd : 0 < dt) (he : 0 < B.efficiency)
    (hT : 0 ≤ T) (hJ : 0 ≤ J) (hm : 0 < margin A) (hk : 0 < capacity U I k) :
    ExportsAbove U I A k J T B dt X ↔ 0 ≤ cooling B (sourceGain U I) T ∧
      requiredScale U I A k B X T < T ∧
      (∑ i, I i) * requiredScale U I A k B X T < J := by
  have hmin := le_min hT (div_nonneg hJ ht.le)
  have hval := mul_nonneg hm.le (mul_nonneg hmin hk.le)
  rw [shortfall_iff U I A k B X hI hc hd he, saturationDrive,
    or_iff_right_of_imp (fun h => h.trans_le hval), ← lt_div_iff₀' ht, ← lt_min_iff,
    requiredScale, div_lt_iff₀' (mul_pos hm hk), mul_assoc, mul_comm (capacity U I k)]

/-- With positive shortfall, the squared gap must be strictly below a computable
ceiling even if the incoming spectrum has power to spare. -/
lemma planar_gap_iff (hI : ∀ i, 0 ≤ I i) (ht : 0 < ∑ i, I i)
    (hc : 0 < B.capacity) (hd : 0 < dt) (he : 0 < B.efficiency)
    (hT : 0 ≤ T) (hm : 0 < margin A) (hk : 0 < capacity U I k)
    (hs : 0 < shortfall U I A k B X T) {K V d : ℝ} (hK : 0 < K) (hV : 0 < V)
    (hg : 0 < d) :
    ExportsAbove U I A k (planarLimit K V d) T B dt X ↔
      0 ≤ cooling B (sourceGain U I) T ∧ requiredScale U I A k B X T < T ∧
      d ^ 2 < K * V * Real.sqrt V / ((∑ i, I i) * requiredScale U I A k B X T) := by
  have hp : 0 < requiredScale U I A k B X T := div_pos hs (mul_pos hm hk)
  rw [current_threshold_iff U I A k B X hI ht hc hd he hT (planarLimit_pos hK hV hg).le hm hk,
    planarLimit, lt_div_iff₀ (pow_pos hg 2), lt_div_iff₀' (mul_pos ht hp)]

/-!

## C. Internal consumption

-/

/-- With positive admitted capacity the recirculation threshold is open.
When bypass already exceeds the target, the threshold is immaterial. -/
lemma recirculation_iff (hI : ∀ i, 0 ≤ I i) (hc : 0 < B.capacity) (hd : 0 < dt)
    (he : 0 < B.efficiency) (hp : 0 < min T (saturationDrive I J) * capacity U I k) :
    ExportsAbove U I A k J T B dt X ↔ 0 ≤ cooling B (sourceGain U I) T ∧
      (shortfall U I A k B X T < 0 ∨ A.recirculation <
        1 - A.heat - shortfall U I A k B X T / (min T (saturationDrive I J) * capacity U I k)) := by
  rw [shortfall_iff U I A k B X hI hc hd he, ← div_lt_iff₀ hp, margin, lt_sub_comm]

end ClassicalMechanics.DirectConverter
