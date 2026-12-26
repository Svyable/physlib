/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module


public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.ThermalFit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Continuous temperature certificates for thermal fits

Integer comparisons control heating less square-root radiation between grid points.

## i. Overview

A cell supplies its upper endpoint, a lower bound for the exponential argument
and a lower bound for the radiation loss per temperature. Its lower endpoint is
the preceding cell's upper endpoint. The check clears denominators after cubing
the argument and raising the yield to the sixth power. A reverse check at one
temperature supplies a lower witness for the maximum yield.

## ii. Key results

- `cell_sound` bounds the corrected yield throughout a closed cell.
- `cover_sound` joins consecutive cells without any interpolation assumption.
- `witness_sound` verifies a specific operating temperature.

## iii. Table of contents

- A. Rational shape and argument bounds
- B. Upper bounds
- C. Lower witness

## iv. References

* The rate and scaling conventions are those of `ThermalFit`.
-/

@[expose] public section

namespace ClassicalMechanics.DirectConverter

open Real

/-!

## A. Rational shape and argument bounds

-/

variable (F : ThermalFit) {T : ℝ} {l h x u p q : ℕ}

lemma shape_lower (hl : (l : ℝ) ≤ 10000 * T) (hh : 10000 * T ≤ h)
    (hp : 0 < correctionBound F.top l h) (hq : 0 < correctionBound F.bottom l h) :
    0 < (correctionBound F.bottom h l : ℝ) ∧
    (correctionBound F.top l h : ℝ) / correctionBound F.bottom h l ≤ fitShape F T := by
  have hb := fit_shape_bounds F.bottom hq hl hh
  have ha := fit_shape_bounds F.top hp hl hh
  have hd := lt_of_lt_of_le (Nat.cast_pos.mpr hq) hb.1
  exact ⟨hd.trans_le hb.2, div_le_div₀ ((Nat.cast_nonneg _).trans ha.1) ha.1 hd hb.2⟩

lemma shape_point (l : ℕ) (hp : 0 < correctionBound F.top l l)
    (hq : 0 < correctionBound F.bottom l l) :
    fitShape F (l / 10000) = (correctionBound F.top l l : ℝ) / correctionBound F.bottom l l := by
  have hb := fit_shape_bounds F.bottom hq (le_refl (l : ℝ)) le_rfl
  have ha := fit_shape_bounds F.top hp (le_refl (l : ℝ)) le_rfl
  rw [fitShape, mul_div_cancel₀ _ (by norm_num : (10000 : ℝ) ≠ 0),
    le_antisymm ha.2 ha.1, le_antisymm hb.2 hb.1]

lemma fit_cube {z : ℝ} (hz : 0 ≤ z) : (z ^ (3 : ℝ)⁻¹) ^ 3 = z := by
  simpa only [Nat.cast_ofNat] using rpow_inv_natCast_pow hz (by decide : (3 : ℕ) ≠ 0)

lemma fit_sixth {z : ℝ} (hz : 0 ≤ z) : (z ^ (6 : ℝ)⁻¹) ^ 6 = z := by
  simpa only [Nat.cast_ofNat] using rpow_inv_natCast_pow hz (by decide : (6 : ℕ) ≠ 0)

lemma argument_lower (ht : 0 < T) (hh : 10000 * T ≤ h) (hq : 0 < (q : ℝ))
    (hs : (p : ℝ) / q ≤ fitShape F T)
    (hx : x ^ 3 * 10 ^ 8 * h * q ≤ F.barrier ^ 3 * p * 1000000 ^ 3) :
    (x : ℝ) / 1000000 ≤ fitArgument F T := by
  have hh' : 0 < (h : ℝ) := lt_of_lt_of_le (by positivity) hh
  have hz : 0 ≤ fitShape F T := le_trans (by positivity) hs
  unfold fitArgument
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ (0 : ℕ)),
    fit_cube (by positivity)]
  calc
    _ ≤ (F.barrier : ℝ) ^ 3 * (p / (q : ℝ)) / (10000 ^ 3 * (h / 10000 : ℝ)) := by
      have h' : (x : ℝ) ^ 3 * 10 ^ 8 * h * q ≤ (F.barrier : ℝ) ^ 3 * p * 1000000 ^ 3 := by
        exact_mod_cast hx
      field_simp
      linarith
    _ ≤ _ := by
      have he : T ≤ (h : ℝ) / 10000 := by linarith
      gcongr

lemma argument_upper (hl : 0 < l) (hq : 0 < q)
    (hs : fitShape F (l / 10000) = (p : ℝ) / q)
    (hx : F.barrier ^ 3 * p * 1000000 ^ 3 ≤ x ^ 3 * 10 ^ 8 * l * q) :
    fitArgument F (l / 10000) ≤ (x : ℝ) / 1000000 := by
  rw [fitArgument, hs, ← pow_le_pow_iff_left₀ (by positivity) (by positivity)
    (by decide : 3 ≠ (0 : ℕ)), fit_cube (by positivity)]
  have h' : (F.barrier : ℝ) ^ 3 * p * 1000000 ^ 3 ≤ (x : ℝ) ^ 3 * 10 ^ 8 * l * q := by
    exact_mod_cast hx
  field_simp
  linarith

/-!

## B. Upper bounds

-/

lemma thermal_upper (hl : 0 < l) (hp : 0 < p) (hq : 0 < (q : ℝ)) (hd : 0 < F.divisor)
    (ht : (l : ℝ) ≤ 10000 * T) (hs : (p : ℝ) / q ≤ fitShape F T)
    (hx : (x : ℝ) / 1000000 ≤ fitArgument F T)
    (hu : (F.amplitude * expScale * 1000000) ^ 6 * 10000 ^ F.degree * q ^ 5 ≤
      (F.divisor * u * floorSquares (expScale + x) 24) ^ 6 * l ^ F.degree * p ^ 5) :
    thermalYield F T ≤ (u : ℝ) / 1000000 := by
  have hz : 0 < fitShape F T := lt_of_lt_of_le (by positivity) hs
  have ht' : 0 < T := by have := Nat.cast_pos (α := ℝ) |>.mpr hl; linarith
  have he := fit_exp_lower (expScale + x) (x := fitArgument F T) (by push_cast; linarith)
  have hw : 0 < (expScale : ℝ) := by norm_num [expScale]
  rw [thermalYield, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (by positivity),
    div_le_iff₀ (by positivity), ← pow_le_pow_iff_left₀ (by positivity) (by positivity)
      (by decide : 6 ≠ (0 : ℕ)), mul_pow, mul_pow,
      fit_sixth (by positivity)]
  calc
    _ ≤ ((u : ℝ) / 1000000) ^ 6 *
        (((l : ℝ) / 10000) ^ F.degree * ((p : ℝ) / q) ^ 5) *
        ((floorSquares (expScale + x) 24 : ℝ) / expScale) ^ 6 := by
      have h' : ((F.amplitude : ℝ) * expScale * 1000000) ^ 6 * 10000 ^ F.degree * (q : ℝ) ^ 5 ≤
          ((F.divisor : ℝ) * u * floorSquares (expScale + x) 24) ^ 6 *
            (l : ℝ) ^ F.degree * (p : ℝ) ^ 5 := by exact_mod_cast hu
      simp only [div_pow]
      field_simp
      linarith
    _ ≤ _ := by
      have hl' : (l : ℝ) / 10000 ≤ T := by linarith
      gcongr

/-- A right endpoint and lower bounds for argument and radiation. -/
structure FitCell where
  stop : ℕ
  argument : ℕ
  loss : ℕ

/-- Net specific heating with radiation coefficient r in millionths. -/
noncomputable def fitNet (r : ℕ) (T : ℝ) : ℝ :=
  thermalYield F T - r / 1000000 / √T

/-- Integer upper check for a closed interval. -/
def checkCell (r target l : ℕ) (c : FitCell) : Bool :=
  let p := correctionBound F.top l c.stop
  let q := correctionBound F.bottom c.stop l
  Nat.ble 1 l && Nat.ble 1 F.divisor && Nat.ble 1 p &&
    Nat.ble 1 (correctionBound F.bottom l c.stop) &&
    Nat.ble (c.argument ^ 3 * 10 ^ 8 * c.stop * q) (F.barrier ^ 3 * p * 1000000 ^ 3) &&
    Nat.ble (c.loss ^ 2 * c.stop) (r ^ 2 * 10000) &&
    Nat.ble ((F.amplitude * expScale * 1000000) ^ 6 * 10000 ^ F.degree * q ^ 5)
      ((F.divisor * (target + c.loss) * floorSquares (expScale + c.argument) 24) ^ 6 *
        l ^ F.degree * p ^ 5)

lemma cell_sound {r target : ℕ} {c : FitCell} (hc : checkCell F r target l c = true)
    (hl : (l : ℝ) ≤ 10000 * T) (hh : 10000 * T ≤ c.stop) :
    fitNet F r T ≤ (target : ℝ) / 1000000 := by
  simp only [checkCell, Bool.and_eq_true, Nat.ble_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨h₁, hd⟩, hp⟩, hq⟩, hx⟩, hr⟩, hu⟩ := hc
  have ht : 0 < T := by
    have : (1 : ℝ) ≤ l := by exact_mod_cast h₁
    linarith
  obtain ⟨hq', hs⟩ := shape_lower F hl hh hp hq
  have ha := argument_lower F ht hh hq' hs hx
  have hb := thermal_upper F h₁ hp hq' hd hl hs ha hu
  have he : (c.loss : ℝ) * √T ≤ r := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ (0 : ℕ)),
      mul_pow, sq_sqrt ht.le]
    have : (c.loss : ℝ) ^ 2 * c.stop ≤ (r : ℝ) ^ 2 * 10000 := by exact_mod_cast hr
    linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg (c.loss : ℝ))]
  have hw : (c.loss : ℝ) / 1000000 ≤ r / 1000000 / √T := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [Nat.cast_add] at hb
  unfold fitNet
  linarith

/-- Check a consecutive cover, ending at exactly the requested right endpoint. -/
def checkCover (r target h : ℕ) : ℕ → List FitCell → Bool
  | l, [] => Nat.ble h l && Nat.ble l h
  | l, c :: cs => checkCell F r target l c && checkCover r target h c.stop cs

/-- The left endpoint is included for every nonempty cover. -/
lemma cover_sound {r target : ℕ} {cs : List FitCell}
    (hc : checkCover F r target h l cs = true) (hne : cs ≠ [])
    (hl : (l : ℝ) ≤ 10000 * T) (hh : 10000 * T ≤ h) :
    fitNet F r T ≤ (target : ℝ) / 1000000 := by
  induction cs generalizing l with
  | nil => exact (hne rfl).elim
  | cons c cs ih =>
    rw [checkCover, Bool.and_eq_true] at hc
    rcases le_total (10000 * T) (c.stop : ℝ) with ht | ht
    · exact cell_sound F hc.1 hl ht
    by_cases hn : cs = []
    · subst cs
      have he := hc.2
      simp only [checkCover, Bool.and_eq_true, Nat.ble_eq] at he
      exact cell_sound F hc.1 hl (hh.trans (by exact_mod_cast he.1))
    exact ih hc.2 hn ht

/-!

## C. Lower witness

-/

/-- Reverse integer test at a single grid temperature. -/
def checkWitness (r target : ℕ) (c : FitCell) : Bool :=
  let l := c.stop
  let p := correctionBound F.top l l
  let q := correctionBound F.bottom l l
  Nat.ble 1 l && Nat.ble 1 F.divisor && Nat.ble 1 p && Nat.ble 1 q &&
    Nat.ble c.argument expScale &&
    Nat.ble (F.barrier ^ 3 * p * 1000000 ^ 3) (c.argument ^ 3 * 10 ^ 8 * l * q) &&
    Nat.ble (r ^ 2 * 10000) (c.loss ^ 2 * l) &&
    Nat.ble ((F.divisor * (target + c.loss) * expScale) ^ 6 * l ^ F.degree * p ^ 5)
      ((F.amplitude * floorSquares (expScale - c.argument) 24 * 1000000) ^ 6 *
        10000 ^ F.degree * q ^ 5)

lemma thermal_lower (hl : 0 < l) (hp : 0 < p) (hq : 0 < q) (hd : 0 < F.divisor)
    (hs : fitShape F (l / 10000) = (p : ℝ) / q) (hx : x ≤ expScale)
    (ha : fitArgument F (l / 10000) ≤ (x : ℝ) / 1000000)
    (hu : (F.divisor * u * expScale) ^ 6 * l ^ F.degree * p ^ 5 ≤
      (F.amplitude * floorSquares (expScale - x) 24 * 1000000) ^ 6 *
        10000 ^ F.degree * q ^ 5) :
    (u : ℝ) / 1000000 ≤ thermalYield F (l / 10000) := by
  have hw : 0 < (expScale : ℝ) := by norm_num [expScale]
  have he := fit_exp_lower (expScale - x) (x := -fitArgument F (l / 10000))
    (by rw [Nat.cast_sub hx]; linarith)
  rw [thermalYield, hs, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 6 ≠ (0 : ℕ)),
    mul_pow, fit_sixth (by positivity), mul_pow]
  have h' : ((F.divisor : ℝ) * u * expScale) ^ 6 * (l : ℝ) ^ F.degree * (p : ℝ) ^ 5 ≤
      ((F.amplitude : ℝ) * floorSquares (expScale - x) 24 * 1000000) ^ 6 *
        10000 ^ F.degree * (q : ℝ) ^ 5 := by exact_mod_cast hu
  simp only [div_pow]
  field_simp
  linarith

lemma witness_sound {r target : ℕ} {c : FitCell} (hc : checkWitness F r target c = true) :
    (target : ℝ) / 1000000 ≤ fitNet F r (c.stop / 10000) := by
  simp only [checkWitness, Bool.and_eq_true, Nat.ble_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hl, hd⟩, hp⟩, hq⟩, hx⟩, ha⟩, hr⟩, hu⟩ := hc
  have hl' : 0 < c.stop := hl
  have hs := shape_point F c.stop hp hq
  have hb := thermal_lower F hl hp hq hd hs hx (argument_upper F hl hq hs ha) hu
  have he : (r : ℝ) ≤ c.loss * √(c.stop / 10000 : ℝ) := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ (0 : ℕ)),
      mul_pow, sq_sqrt (by positivity)]
    have : (r : ℝ) ^ 2 * 10000 ≤ (c.loss : ℝ) ^ 2 * c.stop := by exact_mod_cast hr
    linarith
  have hw : (r : ℝ) / 1000000 / √(c.stop / 10000 : ℝ) ≤ c.loss / 1000000 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [Nat.cast_add] at hb
  unfold fitNet
  linarith

end ClassicalMechanics.DirectConverter
