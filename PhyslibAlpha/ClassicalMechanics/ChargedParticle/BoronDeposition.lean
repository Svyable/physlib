/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.BoronCutoff
public import PhyslibAlpha.KineticTheory.Maxwellian.FastIonSlowing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Passive alpha heating at a two-temperature operating point

Test the alpha deposition required by the common confinement witness.

## i. Overview

Take the state in BoronCutoff with ion thermal energy 295 keV, electron
ratio 0.406, proton to boron ratio 7 and effective logarithms 9. Use the
nominal 8680 keV release divided among three alphas, neglecting incoming
kinetic energy. The speed variables v are normalized so that the energy
of particle j is (8680/3) vⱼ² keV. Allow any split with that total.

Adopt the classical critical energy approximation and the slowing law
of FastIonSlowing. At electron thermal energy S in keV the critical energy
raised to power 3/2 is (14.8 S)^(3/2) times 8 (r + 25/11)/(r + 5).
The factor 8 comes from the mass number 4 of the fast ion. We assume this
approximation, including its extrapolation to low speeds. Its accuracy
for these hot electrons is a separate physical question.

A routing fraction redirects that fraction of the passive electron deposit
to ions without loss. It acts on the deposited power after the stopping
calculation. This tests an ideal allocation, without specifying a wave
mechanism. The conclusion concerns one operating point.

## ii. Key results

- `passive_share_bound` holds for every three-particle birth spectrum.
- `passive_excluded` shows that pure collisional slowing misses the target.
- `routing_fraction_unique` gives a unique required ideal routing fraction.

## iii. Table of contents

- A. Passive heating
- B. Required ion share
- C. Ideal redirection

## iv. References

* W. Ott, E. Speth and A. Stäbler, Slowing-down of Fast Ions in a Plasma,
  IPP 4/161 (1977), equation II.3
  for the approximate critical energy. [ref: ott_1977_slowing]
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

## A. Passive heating

-/

/-- Electron to ion stopping ratio at the mean birth energy U in keV.
The mixture has r protons per fully stripped boron ion. -/
def alphaDrag (U S r : ℝ) : ℝ :=
  let z := U / (14.8 * S)
  z * √z / (8 * ((r + 25 / 11) / (r + 5)))

/-- Stopping ratio at the nominal operating point. -/
def witnessDrag : ℝ := alphaDrag (8680 / 3) (295 * 0.406) 7

lemma witness_drag_lower : 1 / 3 ≤ witnessDrag := by
  let z : ℝ := 8680 / 3 / (14.8 * (295 * 0.406))
  have h : 1.27 ≤ √z := (Real.le_sqrt (by norm_num) (by unfold z; norm_num)).mpr
    (by unfold z; norm_num)
  change 1 / 3 ≤ z * √z / (8 * (((7 : ℝ) + 25 / 11) / (7 + 5)))
  calc
    _ ≤ z * 1.27 / (8 * (((7 : ℝ) + 25 / 11) / (7 + 5))) := by norm_num [z]
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (by norm_num [z])) (by norm_num)

/-- Fraction of the total birth energy delivered to ions by passive slowing. -/
def passiveShare (v : Fin 3 → ℝ) : ℝ := (∑ j, ionDeposit witnessDrag (v j)) / 3

lemma passive_share_bound (v : Fin 3 → ℝ) (hv : ∀ j, 0 ≤ v j) (he : ∑ j, v j ^ 2 = 3) :
    passiveShare v ∈ Icc (0 : ℝ) (218 / 245) := by
  have hk : 0 ≤ witnessDrag := by linarith [witness_drag_lower]
  have h := equal_birth_max hk v hv (by simpa using he)
  rw [Fintype.card_fin, Nat.cast_ofNat] at h
  unfold passiveShare
  exact ⟨div_nonneg (Finset.sum_nonneg (fun j _ => ionDeposit_nonneg hk (hv j))) (by norm_num),
    by linarith [unit_deposit_bound witness_drag_lower]⟩

/-!

## B. Required ion share

-/

/-- Ion share required by simultaneous balances with loss scale d fixed
by the total power surplus. -/
def requiredShare : ℝ :=
  let P := 7 * boronHeating 295
  let R := boronRadiation 295 (295 * 0.406) 7
  let d := (P - R) / (8 + 12 * 0.406)
  (8 * d + boronExchange 9 9 295 0.406 7) / P

lemma required_share_eq {i e d : ℝ} (h : i + e = 7 * boronHeating 295)
    (hi : i = (7 + 1) * d + boronExchange 9 9 295 0.406 7)
    (he : e + boronExchange 9 9 295 0.406 7 =
      boronRadiation 295 (295 * 0.406) 7 + (7 + 5) * 0.406 * d) :
    requiredShare = i / (7 * boronHeating 295) := by
  unfold requiredShare
  dsimp only
  have hd : (7 * boronHeating 295 - boronRadiation 295 (295 * 0.406) 7) /
      (8 + 12 * 0.406) = d := by
    rw [div_eq_iff (by norm_num : (8 : ℝ) + 12 * 0.406 ≠ 0)]
    linarith only [h, hi, he]
  rw [hd, show (8 : ℝ) = 7 + 1 by norm_num, ← hi]

lemma required_share_bounds : requiredShare ∈ Ioo (0.94 : ℝ) 0.99 := by
  obtain ⟨i, e, d, _, _, _, h, hi, he⟩ := shared_witness
  rw [required_share_eq h hi he]
  exact witness_ion_share h hi he

lemma passive_excluded (v : Fin 3 → ℝ) (hv : ∀ j, 0 ≤ v j) (he : ∑ j, v j ^ 2 = 3) :
    passiveShare v < requiredShare := by
  linarith only [(passive_share_bound v hv he).2, required_share_bounds.1]

/-!

## C. Ideal redirection

-/

/-- Ion share after redirecting fraction θ of passive electron heating. -/
def redirectedShare (f θ : ℝ) : ℝ := f + θ * (1 - f)

lemma routing_bounds {f θ : ℝ} (hf : f ∈ Icc (0 : ℝ) (218 / 245))
    (h : redirectedShare f θ = requiredShare) : θ ∈ Ioo (41 / 90 : ℝ) 0.99 := by
  have hp : 0 < 1 - f := by linarith [hf.2]
  unfold redirectedShare at h
  constructor
  · apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [h, hf.2, required_share_bounds.1]
  · apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [h, hf.1, required_share_bounds.2]

/-- The required fraction is unique even among unrestricted real controls. -/
lemma routing_fraction_unique (v : Fin 3 → ℝ) (hv : ∀ j, 0 ≤ v j)
    (he : ∑ j, v j ^ 2 = 3) :
    ∃! θ : ℝ, redirectedShare (passiveShare v) θ = requiredShare := by
  have hf := passive_share_bound v hv he
  have hp : 0 < 1 - passiveShare v := by linarith [hf.2]
  refine ⟨(requiredShare - passiveShare v) / (1 - passiveShare v), ?_, ?_⟩
  · change passiveShare v + (requiredShare - passiveShare v) /
      (1 - passiveShare v) * (1 - passiveShare v) = requiredShare
    rw [div_mul_cancel₀ _ hp.ne']
    ring
  intro θ h
  change passiveShare v + θ * (1 - passiveShare v) = requiredShare at h
  rw [eq_div_iff hp.ne']
  linarith

end ClassicalMechanics.DirectConverter
