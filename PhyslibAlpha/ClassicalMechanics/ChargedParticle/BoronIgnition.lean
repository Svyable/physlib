/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.BoronScreening
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!

# Two-temperature ignition with screened exchange

Eliminate the power split and bound the exchange compatible with ignition.

## i. Overview

Assume complete retention of charged fusion power P with freely adjustable
nonnegative deposits into the ion and electron populations. Strict ignition
means simultaneous steady balances with positive transport losses from both
populations and no external heat. R is electron radiation and Q is ion heat
transferred to electrons. Losses are existential, so this is an ideal budget
test. It leaves confinement, alpha slowing down and stability open.

Use the nominal BoronRadiation fit at ion thermal energy T from 50 to 500 keV,
electron thermal energy T y with 0 < y ≤ 1 and any positive proton to boron
density ratio. The two effective logarithms can differ. A tangent bound on
radiation and an independent lower bound on exchange exclude the whole domain
when both logarithms are at least 15.

## ii. Key results

- `ignition_iff` gives a necessary and sufficient condition for both balances.
- `ignition_export_iff` identifies the corresponding ideal export test.
- `boron_no_ignition` excludes simultaneous balance at high exchange.

## iii. Table of contents

- A. Power balances
- B. Radiation envelope
- C. Exchange floor
- D. Global exclusion

## iv. References

* S. Atzeni and J. Meyer-ter-Vehn, The Physics of Inertial Fusion, equations
  (1.62) to (1.65), table 1.3, page 19. [ref: atzeni_2004_inertial_fusion]
* S. E. Wurzel and S. C. Hsu, Progress toward fusion energy breakeven and gain
  as measured against the Lawson criterion, Appendix D, equations D1 to D3.
  [ref: wurzel_hsu_lawson]
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.DirectConverter

open Real Set

/-!

## A. Power balances

-/

/-- Steady ion and electron balances with positive transport losses I and J. -/
def Ignition (P R Q : ℝ) : Prop :=
  ∃ i e I J : ℝ, 0 ≤ i ∧ 0 ≤ e ∧ 0 < I ∧ 0 < J ∧
    i + e = P ∧ i = I + Q ∧ e + Q = R + J

lemma ignition_iff {P R Q : ℝ} (hq : 0 ≤ Q) : Ignition P R Q ↔ R < P ∧ Q < P := by
  constructor
  · rintro ⟨i, e, I, J, _, he, hi, hj, h, h₁, h₂⟩
    constructor <;> linarith
  · rintro ⟨hr, h⟩
    let d := (P - max R Q) / 2
    have hd : 0 < d := by unfold d; linarith [max_lt hr h]
    have h₁ : 2 * d ≤ P - Q := by unfold d; linarith [le_max_right R Q]
    have h₂ : 2 * d ≤ P - R := by unfold d; linarith [le_max_left R Q]
    exact ⟨d + Q, P - (d + Q), d, P - R - d, by linarith, by linarith,
      hd, by linarith, by ring, rfl, by ring⟩

lemma ignition_export_iff {P R Q : ℝ} (hq : 0 ≤ Q) :
    Ignition P R Q ↔ AlphaExport P Q (R - Q) 1 1 1 0 := by
  have hu : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  rw [ignition_iff hq]
  simpa using (two_temperature_export_iff (P := P) (E := R) (I := 0) zero_lt_one
    le_rfl hu hu le_rfl (show 0 ≤ 0 + Q by simpa)).symm

/-!

## B. Radiation envelope

-/

lemma ion_tangent {x : ℝ} (hx : 0 < x) :
    1 + 1.78 * (0.1157 * (1 + 1.34 * (5 * x - 1))) ≤ ionFactor x := by
  have hc : (0.1157 : ℝ) ≤ (0.2 : ℝ) ^ (1.34 : ℝ) := by
    by_contra! h
    have hp := pow_lt_pow_left₀ h (by positivity) (by decide : (50 : ℕ) ≠ 0)
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 0.2),
      show (1.34 : ℝ) * (50 : ℕ) = (67 : ℕ) by norm_num, Real.rpow_natCast] at hp
    norm_num at hp
  have h := one_add_mul_self_le_rpow_one_add (show -1 ≤ 5 * x - 1 by linarith)
    (by norm_num : (1 : ℝ) ≤ 1.34)
  rw [show 1 + (5 * x - 1) = 5 * x by ring] at h
  have hl := (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 0.1157)).trans
    (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 0.2) (by positivity),
    show (0.2 : ℝ) * (5 * x) = x by ring] at hl
  unfold ionFactor
  linarith

lemma electron_tangent {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    0 ≤ electronFactor x ∧ 2.12 * (x + 0.85 * (0.4 * x - 0.04)) ≤ electronFactor x := by
  have h := Real.rpow_le_rpow_of_exponent_ge hx hx' (by norm_num : (2 : ℝ) ≤ 2.5)
  rw [Real.rpow_two] at h
  have hl : 2.12 * x * (1 + 0.85 * x) ≤ electronFactor x := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [mul_nonneg hx.le (sub_nonneg.mpr hx')]
  exact ⟨le_trans (by positivity) hl, by linarith [sq_nonneg (x - 0.2)]⟩

lemma radiation_envelope {T y r : ℝ} (ht : 0 < T) (hy : 0 < y)
    (hs : T * y ≤ 511) (hr : 0 < r) :
    r * (√y * (15.74 + 43 * (T * y / 511))) ≤ boronRadiation T (T * y) r := by
  let x := T * y / 511
  have hx : 0 < x := by unfold x; positivity
  have hi : 0 ≤ ionFactor x := by unfold ionFactor; positivity
  obtain ⟨he, he'⟩ := electron_tangent hx (by unfold x; linarith)
  have hm : 52.36 * r ≤ (r + 5) * (r + 25) := by linarith [sq_nonneg (r - 11.18)]
  have hn : 20 * r ≤ (r + 5) ^ 2 := by linarith [sq_nonneg (r - 5)]
  have hl : 15.74 + 43 * x ≤ 0.3333 * (52.36 * ionFactor x + 20 * electronFactor x) := by
    linarith only [ion_tangent hx, he', hx]
  rw [boronRadiation, mul_div_cancel_left₀ _ ht.ne', mul_left_comm r,
    mul_assoc (0.3333 : ℝ), mul_left_comm (0.3333 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change r * (15.74 + 43 * x) ≤ 0.3333 * ((r + 5) * (r + 25) * ionFactor x +
    (r + 5) ^ 2 * electronFactor x)
  linarith only [mul_le_mul_of_nonneg_left hl hr.le, mul_le_mul_of_nonneg_right hm hi,
    mul_le_mul_of_nonneg_right hn he]

/-!

## C. Exchange floor

-/

lemma drag_floor {T y ε U : ℝ} (ht : 0 < T) (hy : 0 < y) (hy' : y ≤ 1)
    (he : 0 < ε) (hu : (y + ε) * √(y + ε) ≤ U) :
    1 - y ≤ ionDrag ε T y * (T * U) := by
  have hd : 0 < T * ((y + ε) * √(y + ε)) := by positivity
  calc
    _ = ionDrag ε T y * (T * ((y + ε) * √(y + ε))) :=
      (div_mul_cancel₀ _ hd.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu ht.le)
      (div_nonneg (sub_nonneg.mpr hy') hd.le)

lemma exchange_floor {T y r Lp Lb U : ℝ} (ht : 0 < T) (hy : 0 < y) (hy' : y ≤ 1)
    (hr : 0 < r) (hp : 15 ≤ Lp) (hb : 15 ≤ Lb)
    (hu : (y + 0.00055) * √(y + 0.00055) ≤ U) :
    3150 * r * (1 - y) ≤ boronExchange Lp Lb T y r * (T * U) := by
  have hu' : (y + 0.00005) * √(y + 0.00005) ≤ U := by
    refine le_trans ?_ hu
    exact mul_le_mul (by linarith) (Real.sqrt_le_sqrt (by linarith)) (by positivity)
      (by positivity)
  have h₁ := mul_le_mul hp (drag_floor ht hy hy' (by norm_num) hu)
    (sub_nonneg.mpr hy') (by linarith)
  have h₂ := mul_le_mul hb (drag_floor ht hy hy' (by norm_num) hu')
    (sub_nonneg.mpr hy') (by linarith)
  have hm : 14 * r ≤ (r + 5) * (r + 25 / 11) := by
    linarith [sq_nonneg (r - 3.365)]
  unfold boronExchange
  linarith only [mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hy'),
    mul_le_mul_of_nonneg_left h₁ (show 0 ≤ r * (r + 5) by positivity),
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ r + 5 by positivity)]

lemma exchange_required {T y r Lp Lb U : ℝ} (ht : T ∈ boronRange)
    (hy : 0 < y) (hy' : y ≤ 1) (hr : 0 < r) (hp : 15 ≤ Lp) (hb : 15 ≤ Lb)
    (hu : (y + 0.00055) * √(y + 0.00055) ≤ U)
    (hq : boronExchange Lp Lb T y r < r * boronHeating T) :
    3150 * (1 - y) < 17.87 * (T * U) := by
  have ht' : 0 < T := by linarith [ht.1]
  have hu' : 0 < U := lt_of_lt_of_le (by positivity) hu
  have hf := hq.trans_le (mul_le_mul_of_nonneg_left (boron_cap ht) hr.le)
  apply lt_of_mul_lt_mul_left _ hr.le
  linarith only [exchange_floor ht' hy hy' hr hp hb hu,
    mul_lt_mul_of_pos_right hf (show 0 < T * U by positivity)]

/-!

## D. Global exclusion

-/

lemma cold_exchange_excluded {T y r Lp Lb : ℝ} (ht : T ∈ boronRange)
    (hy : 0 < y) (hc : y ≤ 0.3) (hr : 0 < r) (hp : 15 ≤ Lp) (hb : 15 ≤ Lb)
    (hq : boronExchange Lp Lb T y r < r * boronHeating T) : False := by
  have hs : √(y + 0.00055) ≤ 0.55 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
  have hu : (y + 0.00055) * √(y + 0.00055) ≤ 0.17 :=
    (mul_le_mul (show y + 0.00055 ≤ 0.301 by linarith) hs (by positivity)
      (by norm_num)).trans (by norm_num)
  linarith only [exchange_required ht hy (by linarith) hr hp hb hu hq, hc, ht.2]

lemma warm_exchange_ceiling {y : ℝ} (hc : 0.3 < y) :
    (y + 0.00055) * √(y + 0.00055) ≤ 1.006 * y * √y := by
  have hy : 0 < y := by linarith
  have hs : √(y + 0.00055) ≤ 1.002 * √y := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow, Real.sq_sqrt hy.le]
    exact ⟨by positivity, by linarith⟩
  have h := mul_le_mul (show y + 0.00055 ≤ 1.002 * y by linarith) hs
    (by positivity) (by positivity)
  linarith only [h, show 0 ≤ y * √y by positivity]

lemma exchange_nonneg {T y r Lp Lb : ℝ} (ht : 0 < T) (hy : 0 < y) (hy' : y ≤ 1)
    (hr : 0 < r) (hp : 0 ≤ Lp) (hb : 0 ≤ Lb) : 0 ≤ boronExchange Lp Lb T y r := by
  have : 0 ≤ 1 - y := sub_nonneg.mpr hy'
  unfold boronExchange ionDrag
  positivity

/-- Exclusion for all mixtures and all allowed pairs of temperatures.
The effective screening logarithms need only obey a one-sided bound. -/
lemma boron_no_ignition {T y r Lp Lb : ℝ} (ht : T ∈ boronRange)
    (hy : 0 < y) (hy' : y ≤ 1) (hr : 0 < r) (hp : 15 ≤ Lp) (hb : 15 ≤ Lb) :
    ¬ Ignition (r * boronHeating T) (boronRadiation T (T * y) r)
      (boronExchange Lp Lb T y r) := by
  have ht' : 0 < T := by linarith [ht.1]
  have hs : T * y ≤ 511 :=
    (mul_le_of_le_one_right ht'.le hy').trans (by linarith [ht.2])
  have hz := exchange_nonneg ht' hy hy' hr (by linarith : 0 ≤ Lp) (by linarith : 0 ≤ Lb)
  intro hi
  obtain ⟨hR, hQ⟩ := (ignition_iff hz).mp hi
  have hf : 0 < boronHeating T := pos_of_mul_pos_right (hz.trans_lt hQ) hr.le
  have hcool : y < 0.6 := by
    by_contra! h
    have he : 0.6 * T ≤ T * y := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h ht'.le
    exact (boron_radiation_gap ht he hs hr
      (show boronHeating T ≤ 1.02 * boronHeating T by linarith)).not_ge hR.le
  rcases le_or_gt y 0.3 with hc | hc
  · exact cold_exchange_excluded ht hy hc hr hp hb hQ
  have h₁ := exchange_required ht hy hy' hr hp hb (warm_exchange_ceiling hc) hQ
  have h₂ := lt_of_mul_lt_mul_left ((radiation_envelope ht' hy hs hr).trans_lt
    (hR.trans_le (mul_le_mul_of_nonneg_left (boron_cap ht) hr.le))) hr.le
  have hl : 0.54 ≤ √y := (Real.le_sqrt (by norm_num) hy.le).mpr (by linarith)
  have hu : √y ≤ 0.775 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
  have hh := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
  linarith only [h₁, h₂, Real.sq_sqrt hy.le, hh, hu, hl]

end ClassicalMechanics.DirectConverter
