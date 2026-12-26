/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringDensity

/-!
# A rational search for bounded steering models

Each finite search uses rational comparisons and a maximum over a finite type.

## i. Overview

Interpret the same grid indices directly over the rationals. Order reflection
identifies passing codes with the real trial predicate. A failed code scores
minus one, the smallest signed grid value.

## ii. Key results

- `Steering.pass_cast` connects the executable test with scalar feasibility.
- `Steering.meshMaximum` computes a rational number for any budget and resolution.

## iii. Table of contents

- A. Rational arithmetic
- B. Comparing scores

## iv. References

* None.

-/

@[expose] public section

namespace Steering

variable {k n : ℕ}

/-! ## A. Rational arithmetic -/

/-- Rational coordinates of one signed grid point. -/
def rationalNode (n : ℕ) (j : Fin (n+1)) : ℚ := 2 * j.val / (n : ℚ) - 1

/-- One column after centering, padding, and normalization. -/
def rationalColumn (m : ℚ) (u : MeshRow k n) (i : Fin k) : ℚ :=
  (rationalNode n (u i) - ((∑ j, rationalNode n (u j)) - m) / k + m * (8 * (1 / n))) /
    (1 + 8*k*(1 / (n : ℚ)))

/-- One rational moment test. -/
def RationalRow (p x y z : Fin k → ℚ) (u : MeshRow k n) (ε a b c : ℚ) : Prop :=
  (∀ i, |rationalNode n (u i)| ≤ 1) ∧ |∑ i, rationalNode n (u i) * p i| ≤ ε ∧
    |(∑ i, rationalNode n (u i) * x i) - a| ≤ ε ∧
    |(∑ i, rationalNode n (u i) * y i) - b| ≤ ε ∧
    |(∑ i, rationalNode n (u i) * z i) - c| ≤ ε

/-- All positivity, balance, and report tests in rational arithmetic. -/
def RationalPass (u : TrialCode k n) : Prop :=
  let p := rationalColumn 1 (u.1 0)
  let x := rationalColumn 0 (u.1 1)
  let y := rationalColumn 0 (u.1 2)
  let z := rationalColumn 0 (u.1 3)
  let v := rationalNode n u.2
  let ε := 20*k*(1 / (n : ℚ))
  ((∀ i, 0 ≤ p i ∧ x i ^ 2 + y i ^ 2 + z i ^ 2 ≤ p i ^ 2) ∧
    ∑ i, p i = 1 ∧ ∑ i, x i = 0 ∧ ∑ i, y i = 0 ∧ ∑ i, z i = 0) ∧
    RationalRow p x y z (u.1 4) ε (v * (2/3)) (v * (2/3 * -(1/4))) (v * (1/3 * -(1/4))) ∧
    RationalRow p x y z (u.1 5) ε (v * (2/3 * -(1/4))) (v * (2/3)) (v * (1/3 * -(1/4))) ∧
    RationalRow p x y z (u.1 6) ε (v * (2/3 * -(1/4))) (v * (2/3 * -(1/4))) (v * (1/3))

lemma pass_cast (u : TrialCode k n) : RationalPass u ↔ MeshPass u := by
  simp only [RationalPass, RationalRow, ← Rat.cast_le (K := ℝ), ← Rat.cast_inj (α := ℝ),
    rationalColumn, rationalNode]
  push_cast
  rfl

/-! ## B. Comparing scores -/

/-- Visibility if all tests pass and the lowest grid value otherwise. -/
def meshScore (u : TrialCode k n) : ℚ := by
  letI : Decidable (RationalPass u) := by
    unfold RationalPass RationalRow
    infer_instance
  exact if RationalPass u then rationalNode n u.2 else -1

/-- Exhaustive rational benchmark. The enumeration grows as `(n+1)^(7*k+1)`. -/
def meshMaximum (k n : ℕ) : ℚ :=
  Finset.univ.sup' Finset.univ_nonempty (meshScore (k := k) (n := n))

lemma score_pass (u : TrialCode k n) (h : MeshPass u) :
    (meshScore u : ℝ) = nodeValue n u.2 := by
  simp [meshScore, (pass_cast u).mpr h, rationalNode, nodeValue]

lemma score_fail (u : TrialCode k n) (h : ¬ MeshPass u) :
    (meshScore u : ℝ) = -1 := by
  simp [meshScore, mt (pass_cast u).mp h]

end Steering
