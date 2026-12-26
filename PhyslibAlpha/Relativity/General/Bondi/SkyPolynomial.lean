/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Bondi.SpinTwo
public import Mathlib.Tactic.NormNum

/-!
# Polynomial evaluation of the spherical Laplacian

Reduce iterated angular derivatives to a recurrence in two Cartesian coordinates.

## i. Overview

Coordinates x and y are restrictions of ambient linear functions, so the
same recurrence works at the poles. We carry the Gram matrix of the frame
through the calculation. Its entries are invariant under both horizontal
rotations. On an orthonormal frame the mixed term drops out.

## ii. Key results

- `lap_gram` lets a row inner product pass through the Laplacian.
- `lap_mono` reduces the degree by zero or two.

## iii. Table of contents

- A. Frame invariants
- B. Differentiation of powers
- C. Two-coordinate recurrence

## iv. References

* Direct calculation from the frame rotations in `SpinTwo`.
-/

@[expose] public section

namespace GeneralRelativity.Bondi.Sky

open MvPolynomial

open Leg

/-!
## A. Frame invariants
-/

/-- Radial coordinate. -/
noncomputable def coord (i : Fin 3) : Field := X (radial, i)

/-- Inner product of two rows of the frame matrix. -/
noncomputable def gram (i j : Fin 3) : Field :=
  coord i * coord j + east (coord i) * east (coord j) + north (coord i) * north (coord j)

private lemma parallel (i j : Fin 3) : east (gram i j) = 0 ∧ north (gram i j) = 0 := by
  simp only [gram, coord, east, north, map_add, Derivation.leibniz, smul_eq_mul,
    mkDerivation_X, map_zero]
  constructor <;> ring

/-- Row inner products pass unchanged through the angular Laplacian. -/
lemma lap_gram (i j : Fin 3) (p : Field) : lap (gram i j * p) = gram i j * lap p := by
  simp only [lap, Derivation.leibniz, smul_eq_mul, (parallel i j).1, (parallel i j).2,
    mul_zero, add_zero]
  ring

/-- A constant real coefficient passes through the angular Laplacian. -/
lemma lap_coeff (r : ℝ) (p : Field) : lap (C r * p) = C r * lap p := by
  simp only [lap, Derivation.leibniz, smul_eq_mul, derivation_C, mul_zero, add_zero]
  ring

/-- Linearity on sums. -/
lemma lap_add (p q : Field) : lap (p + q) = lap p + lap q := by
  simp only [lap, map_add]
  abel

/-- Linearity on differences. -/
lemma lap_sub (p q : Field) : lap (p - q) = lap p - lap q := by
  simp only [lap, map_sub]
  abel

/-!
## B. Differentiation of powers
-/

private lemma second_pow (D : Derivation ℝ Field Field) (p : Field)
    (h : D (D p) = -p) (n : ℕ) :
    D (D (p ^ n)) =
      (n : Field) * (n - 1 : Field) * p ^ (n - 2) * D p ^ 2 - n * p ^ n := by
  rcases n with _ | _ | n
  · simp [Derivation.map_one_eq_zero]
  · simp [h]
  · simp only [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Derivation.leibniz,
      Derivation.map_natCast, h, Nat.add_sub_cancel, show n + 1 + 1 - 2 = n by omega,
      Nat.cast_succ]
    rw [pow_succ p (n + 1), pow_succ p n]
    ring

private lemma lap_power (i : Fin 3) (n : ℕ) :
    lap (coord i ^ n) = (n : Field) * (n - 1 : Field) * (gram i i * coord i ^ (n - 2)) -
      n * (n + 1 : Field) * coord i ^ n := by
  have he : east (east (coord i)) = -coord i := by simp [coord, east, mkDerivation_X]
  have hn : north (north (coord i)) = -coord i := by simp [coord, north, mkDerivation_X]
  rw [lap, second_pow east _ he, second_pow north _ hn, gram]
  rcases n with _ | _ | n
  · simp
  · simp only [Nat.cast_one]
    ring
  · rw [show n + 1 + 1 - 2 = n by omega, pow_succ (coord i) (n + 1), pow_succ (coord i) n]
    ring

private lemma lap_mul (p q : Field) :
    lap (p * q) = lap p * q + p * lap q +
      2 * (east p * east q + north p * north q) := by
  simp only [lap, Derivation.leibniz, smul_eq_mul, map_add]
  ring

/-!
## C. Two-coordinate recurrence
-/

/-- A two-coordinate monomial. -/
noncomputable def mono (a b : ℕ) : Field := coord 0 ^ a * coord 1 ^ b

private lemma mixed (a b : ℕ) :
    east (coord 0 ^ a) * east (coord 1 ^ b) + north (coord 0 ^ a) * north (coord 1 ^ b) =
      a * (b : Field) * (gram 0 1 * mono (a - 1) (b - 1) - mono a b) := by
  simp only [gram, mono, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  cases a <;> cases b <;> simp only [Nat.add_sub_cancel, Nat.cast_zero, pow_succ] <;> ring

/-- The exact two-coordinate recurrence. Gram terms are retained so that the
identity can be differentiated a second time before specializing to a frame. -/
lemma lap_mono (a b : ℕ) :
    lap (mono a b) =
      C ((a : ℝ) * (a - 1 : ℝ)) * (gram 0 0 * mono (a - 2) b) +
      C ((b : ℝ) * (b - 1 : ℝ)) * (gram 1 1 * mono a (b - 2)) +
      C (2 * (a : ℝ) * b) * (gram 0 1 * mono (a - 1) (b - 1)) -
      C (((a : ℝ) + b) * (a + b + 1 : ℝ)) * mono a b := by
  unfold mono
  rw [lap_mul, lap_power, lap_power, mixed]
  simp only [mono, map_mul, map_add, map_sub, map_natCast, map_one, map_ofNat]
  ring

end GeneralRelativity.Bondi.Sky
