/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.BoronIgnition
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Common confinement and a sharp screening threshold

Characterize strict proton-boron ignition with a shared energy confinement time.

## i. Overview

In the nominal model of BoronIgnition require a single positive loss scale d.
Ideal thermal energies are proportional to number density times temperature,
so ion and electron losses are (r + 1)d and (r + 5)y d. The ion thermal energy
is T in keV, the electron thermal energy is T y and r is the proton to boron
density ratio. Require both alpha deposits to be strictly positive. The split
and loss scale are determined by the two balances and complete alpha retention.

Assume a common positive effective logarithm L for the two channels. Take the
supremum of the admissible upper endpoints over all radiation-compatible
states in the fit range with colder electrons. This gives a strict cutoff,
with no requirement that an optimizer exist. A witness uses T = 295,
y = 0.406 and r = 7. No density law for screening or alpha deposition
is imposed. The cutoff is conditional on the transport and fit assumptions.

## ii. Key results

- `shared_ignition_iff` eliminates the shared loss scale and both deposits.
- `witness_ion_share` bounds the required fraction of alpha power deposited in ions.
- `shared_witness` gives a simultaneous balance at L = 9.
- `shared_cutoff_iff` gives a global criterion with a strict endpoint.
- `shared_cutoff_bounds` encloses the critical logarithm.
- `screened_shared_iff` applies the criterion to both screened collision integrals.

## iii. Table of contents

- A. Shared confinement
- B. A feasible mixture
- C. Global threshold
- D. Constant screening

## iv. References

* S. Atzeni and J. Meyer-ter-Vehn, The Physics of Inertial Fusion, equations
  (1.62) to (1.65), table 1.3, page 19. [ref: atzeni_2004_inertial_fusion]
* S. E. Wurzel and S. C. Hsu, Progress toward fusion energy breakeven and gain
  as measured against the Lawson criterion, Appendix D, equations D1 to D3.
  [ref: wurzel_hsu_lawson]
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.DirectConverter

open Real Set KineticTheory

/-!

## A. Shared confinement

-/

/-- Steady balance with strictly positive deposition in both populations
and a common positive inverse confinement scale. -/
def SharedIgnition (P R Q r y : ℝ) : Prop :=
  ∃ i e d : ℝ, 0 < i ∧ 0 < e ∧ 0 < d ∧ i + e = P ∧
    i = (r + 1) * d + Q ∧ e + Q = R + (r + 5) * y * d

lemma shared_implies_ignition {P R Q r y : ℝ} (hr : 0 < r) (hy : 0 < y)
    (h : SharedIgnition P R Q r y) : Ignition P R Q := by
  obtain ⟨i, e, d, hi, he, hd, h₁, h₂, h₃⟩ := h
  exact ⟨i, e, (r + 1) * d, (r + 5) * y * d, hi.le, he.le, by positivity,
    by positivity, h₁, h₂, h₃⟩

lemma shared_ignition_iff {P R Q r y : ℝ} (hr : 0 < r) (hy : 0 < y) (hq : 0 ≤ Q) :
    SharedIgnition P R Q r y ↔ R < P ∧
      (r + 1 + (r + 5) * y) * Q < (r + 1) * R + (r + 5) * y * P := by
  let a := r + 1
  let b := (r + 5) * y
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hab := add_pos ha hb
  change _ ↔ R < P ∧ (a + b) * Q < a * R + b * P
  constructor
  · rintro ⟨i, e, d, _, he, hd, h, h₁, h₂⟩
    change i = a * d + Q at h₁
    change e + Q = R + b * d at h₂
    have hl : P - R = (a + b) * d := by linarith
    refine ⟨sub_pos.mp (hl.symm ▸ mul_pos hab hd), ?_⟩
    have hc : a * R + b * P - (a + b) * Q = (a + b) * e := by
      rw [← sub_sub_self P R, hl, ← h, h₁]
      ring
    exact sub_pos.mp (hc.symm ▸ mul_pos hab he)
  · rintro ⟨h, hu⟩
    let d := (P - R) / (a + b)
    have hd : 0 < d := div_pos (sub_pos.mpr h) hab
    have hl : (a + b) * d = P - R := mul_div_cancel₀ _ hab.ne'
    have he : 0 < P - (a * d + Q) := by
      apply pos_of_mul_pos_right _ hab.le
      linarith only [hu, congrArg (fun t => a * t) hl]
    refine ⟨a * d + Q, P - (a * d + Q), d, by positivity, he, hd, by ring, rfl, ?_⟩
    change P - (a * d + Q) + Q = R + b * d
    linarith

/-!

## B. A feasible mixture

-/

lemma witness_ion_factor :
    ionFactor (295 * 0.406 / 511) ≤ 1 + 1.78 * 0.145 := by
  let x : ℝ := 295 * 0.406 / 511
  have hx : 0 < x := by unfold x; norm_num
  have hx' : x ≤ 1 := by unfold x; norm_num
  have h := Real.rpow_le_rpow_of_exponent_ge hx hx' (by norm_num : (4 / 3 : ℝ) ≤ 1.34)
  have hp : x ^ (4 / 3 : ℝ) ≤ 0.145 := by
    by_contra! hn
    have hc := pow_lt_pow_left₀ hn (by norm_num) (by decide : (3 : ℕ) ≠ 0)
    rw [← Real.rpow_mul_natCast hx.le, show (4 / 3 : ℝ) * (3 : ℕ) = (4 : ℕ) by norm_num,
      Real.rpow_natCast] at hc
    norm_num [x] at hc
  change 1 + 1.78 * x ^ (1.34 : ℝ) ≤ _
  linarith

lemma witness_radiation : boronRadiation 295 (295 * 0.406) 7 ∈ Ioo 115 123 := by
  have hl := radiation_envelope (by norm_num : (0 : ℝ) < 295) (by norm_num : (0 : ℝ) < 0.406)
    (by norm_num) (by norm_num : (0 : ℝ) < 7)
  have ht : (0.637 : ℝ) ≤ √0.406 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hu : √(295 * 0.406 / 295) ≤ 0.638 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  constructor
  · exact lt_of_lt_of_le (by linarith only [ht]) hl
  let x : ℝ := 295 * 0.406 / 511
  have hx : 0 < x := by unfold x; norm_num
  have he : electronFactor x ≤ 2.12 * x * (1 + 1.1 * x + x ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact sub_le_self _ (by positivity)
  have hi := witness_ion_factor
  change ionFactor x ≤ _ at hi
  unfold boronRadiation
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hi (by norm_num))
      (mul_le_mul_of_nonneg_left he (by norm_num))) (by positivity)) ?_
  unfold x
  linarith only [hu]

lemma witness_drag {ε : ℝ} (he : 0 < ε) :
    ionDrag ε 295 0.406 ≤ (1 - 0.406) / (295 * (0.406 * 0.637)) := by
  have hs : 0.637 ≤ √(0.406 + ε) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    (mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) hs (by norm_num)
      (by positivity)) (by norm_num))

lemma witness_exchange : boronExchange 9 9 295 0.406 7 < 117 := by
  unfold boronExchange
  linarith only [witness_drag (by norm_num : (0 : ℝ) < 0.00055),
    witness_drag (by norm_num : (0 : ℝ) < 0.00005)]

lemma witness_exchange_lower : 116.5 < boronExchange 9 9 295 0.406 7 := by
  have h {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 0.00055) :
      (1 - 0.406) / (295 * (0.40655 * 0.638)) ≤ ionDrag ε 295 0.406 := by
    have hs : √(0.406 + ε) ≤ 0.638 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have hu : (0.406 + ε) * √(0.406 + ε) ≤ 0.40655 * 0.638 :=
      mul_le_mul (by linarith) hs (by positivity) (by norm_num)
    rw [div_le_iff₀ (by norm_num)]
    exact drag_floor (by norm_num) (by norm_num) (by norm_num) he hu
  unfold boronExchange
  linarith only [h (by norm_num : (0 : ℝ) < 0.00055) le_rfl,
    h (by norm_num : (0 : ℝ) < 0.00005) (by norm_num)]

/-- At the witness, every balanced split sends between 94 and 99 percent
of the alpha power to ions. A cap at 94 percent would exclude this point. -/
lemma witness_ion_share {i e d : ℝ} (h : i + e = 7 * boronHeating 295)
    (hi : i = (7 + 1) * d + boronExchange 9 9 295 0.406 7)
    (he : e + boronExchange 9 9 295 0.406 7 =
      boronRadiation 295 (295 * 0.406) 7 + (7 + 5) * 0.406 * d) :
    i / (7 * boronHeating 295) ∈ Ioo (0.94 : ℝ) 0.99 := by
  have hp : 0 < 7 * boronHeating 295 := by linarith [boron_witness]
  have hc := boron_cap (show (295 : ℝ) ∈ boronRange by norm_num [boronRange])
  constructor
  · rw [lt_div_iff₀ hp]
    linarith only [h, hi, he, hc, witness_radiation.2, witness_exchange_lower]
  · rw [div_lt_iff₀ hp]
    linarith only [h, hi, he, boron_witness, witness_radiation.1, witness_exchange]

lemma shared_witness : SharedIgnition (7 * boronHeating 295) (boronRadiation 295 (295 * 0.406) 7)
    (boronExchange 9 9 295 0.406 7) 7 0.406 := by
  have hz : 0 ≤ boronExchange 9 9 295 0.406 7 := exchange_nonneg
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [shared_ignition_iff (by norm_num) (by norm_num) hz]
  constructor <;> linarith only [witness_radiation.1, witness_radiation.2, boron_witness,
    witness_exchange]

/-!

## C. Global threshold

-/

/-- Upper endpoint for a fixed radiation-compatible mixture. -/
def screeningLimit (T y r : ℝ) : ℝ :=
  ((r + 1) * boronRadiation T (T * y) r + (r + 5) * y * (r * boronHeating T)) /
    ((r + 1 + (r + 5) * y) * boronExchange 1 1 T y r)

/-- All fixed-state endpoints in the fit range with colder electrons. -/
def screeningLimits : Set ℝ :=
  {x | ∃ T ∈ boronRange, ∃ y ∈ Ioo (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧
    boronRadiation T (T * y) r < r * boronHeating T ∧ x = screeningLimit T y r}

/-- Least upper bound over temperature, temperature ratio and mixture. -/
def sharedCutoff : ℝ := sSup screeningLimits

lemma shared_fixed_iff {L T y r : ℝ} (hl : 0 < L) (ht : T ∈ boronRange)
    (hy : y ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) :
    SharedIgnition (r * boronHeating T) (boronRadiation T (T * y) r)
      (boronExchange L L T y r) r y ↔
    boronRadiation T (T * y) r < r * boronHeating T ∧ L < screeningLimit T y r := by
  have ht' : 0 < T := by linarith [ht.1]
  have hy' := hy.1
  have hq : 0 < boronExchange 1 1 T y r := by
    have : 0 < 1 - y := sub_pos.mpr hy.2
    unfold boronExchange ionDrag
    positivity
  have hd := exchange_nonneg ht' hy.1 hy.2.le hr hl.le hl.le
  rw [shared_ignition_iff hr hy.1 hd, screeningLimit, lt_div_iff₀ (by positivity),
    show (r + 1 + (r + 5) * y) * boronExchange L L T y r =
      L * ((r + 1 + (r + 5) * y) * boronExchange 1 1 T y r) by unfold boronExchange; ring]

lemma screening_limits_bounded : 15 ∈ upperBounds screeningLimits := by
  rintro _ ⟨T, ht, y, hy, r, hr, hR, rfl⟩
  by_contra! h
  have hi := (shared_fixed_iff (by norm_num : (0 : ℝ) < 15) ht hy hr).mpr ⟨hR, h⟩
  exact boron_no_ignition ht hy.1 hy.2.le hr le_rfl le_rfl (shared_implies_ignition hr hy.1 hi)

lemma screening_limit_witness : screeningLimit 295 0.406 7 ∈ screeningLimits ∧
    9 < screeningLimit 295 0.406 7 := by
  have ht : (295 : ℝ) ∈ boronRange := by norm_num [boronRange]
  have hy : (0.406 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h := (shared_fixed_iff (by norm_num) ht hy (by norm_num)).mp shared_witness
  exact ⟨⟨_, ht, _, hy, 7, by norm_num, h.1, rfl⟩, h.2⟩

lemma shared_cutoff_bounds : sharedCutoff ∈ Ioc (9 : ℝ) 15 :=
  ⟨screening_limit_witness.2.trans_le
    (le_csSup ⟨15, screening_limits_bounded⟩ screening_limit_witness.1),
    csSup_le ⟨_, screening_limit_witness.1⟩ screening_limits_bounded⟩

/-- Strict global ignition criterion for the shared confinement model. -/
lemma shared_cutoff_iff {L : ℝ} (hl : 0 < L) :
    (∃ T ∈ boronRange, ∃ y ∈ Ioo (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧
      SharedIgnition (r * boronHeating T) (boronRadiation T (T * y) r)
        (boronExchange L L T y r) r y) ↔ L < sharedCutoff := by
  constructor
  · rintro ⟨T, ht, y, hy, r, hr, hi⟩
    obtain ⟨hR, hu⟩ := (shared_fixed_iff hl ht hy hr).mp hi
    exact hu.trans_le (le_csSup ⟨15, screening_limits_bounded⟩ ⟨T, ht, y, hy, r, hr, hR, rfl⟩)
  · intro h
    by_contra hn
    apply h.not_ge
    apply csSup_le ⟨_, screening_limit_witness.1⟩
    rintro _ ⟨T, ht, y, hy, r, hr, hR, rfl⟩
    exact le_of_not_gt (fun hu => hn ⟨T, ht, y, hy, r, hr,
      (shared_fixed_iff hl ht hy hr).mpr ⟨hR, hu⟩⟩)

/-!

## D. Constant screening

-/

/-- The shared cutoff applied directly to the two screened collision
integrals. The positive constant angular parameter is common to both ions. -/
lemma screened_shared_iff {a b K A : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < K)
    (hA : 0 < A) (hm : b / a = 0.00055) :
    (∃ T ∈ boronRange, ∃ y ∈ Ioo (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧
      SharedIgnition (r * boronHeating T) (boronRadiation T (T * y) r)
        (15 / heatScale K a b * (r + 5) *
          (r * (collisionHeat K a b T (T * y) (fun _ => A) / √T) +
            collisionHeat (5 * K) (11 * a) b T (T * y) (fun _ => A) / √T)) r y) ↔
      transportLog A < sharedCutoff := by
  have hc : 0 < heatScale K a b := by unfold heatScale; positivity
  have hs (T : ℝ) (ht : T ∈ boronRange) (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) (r : ℝ) :=
    boron_exchange_eq (15 / heatScale K a b) K r ha hb (by linarith [ht.1] : 0 < T)
      hy.1 hm (div_mul_cancel₀ _ hc.ne') (A := fun _ => A) (B := fun _ => A)
      (fun _ _ => hA) (fun _ _ => hA)
  simp only [effectiveLog_const] at hs
  rw [← shared_cutoff_iff (transportLog_pos hA)]
  constructor
  · rintro ⟨T, ht, y, hy, r, hr, hi⟩
    rw [hs T ht y hy r] at hi
    exact ⟨T, ht, y, hy, r, hr, hi⟩
  · rintro ⟨T, ht, y, hy, r, hr, hi⟩
    exact ⟨T, ht, y, hy, r, hr, by rw [hs T ht y hy r]; exact hi⟩

end ClassicalMechanics.DirectConverter
