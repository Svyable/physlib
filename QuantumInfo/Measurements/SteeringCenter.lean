/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringCube
import Mathlib.Tactic.Module

/-!
# Three settings at arbitrary relative angles

A common model exists exactly when four signed sums fit around a common center
with total radius four.

## i. Overview

Absorb each visibility into its traceless Hermitian observable. Pair the eight
joint blocks at opposite vertices of the cube. Their four differences determine
the three marginals, leaving a common displacement free. Removing the trace of
each difference preserves the prescribed contrasts. The sum of the traces of
the two blocks bounds the radius needed by each pair.

Conversely the four order intervals give eight positive blocks explicitly.
The result works for coplanar, repeated and zero directions as well.

## ii. Key results

- `Steering.center_of_cube` derives the four constraints from any joint table.
- `Steering.cube_of_center` constructs the positive table.
- `Steering.triple_center_iff` gives the exact criterion without orthogonality.

## iii. Table of contents

- A. Order intervals and opposite vertices
- B. Necessary conditions
- C. Reconstruction

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

variable {A B C : HermitianMat Qubit ℂ}

/-! ## A. Order intervals and opposite vertices -/

/-- The matrix lies between the two scalar matrices with entries `-r` and `r` on the diagonal. -/
def InRadius (T : HermitianMat Qubit ℂ) (r : ℝ) : Prop :=
  0 ≤ r • (1 : HermitianMat Qubit ℂ) + T ∧ 0 ≤ r • (1 : HermitianMat Qubit ℂ) - T

/-- Four signed sums around the center `-W`. Any unused radius is allowed in the intervals. -/
def FitsCenter (A B C : HermitianMat Qubit ℂ) : Prop :=
  ∃ (W : HermitianMat Qubit ℂ) (r s t u : ℝ), r + s + t + u = 4 ∧
    InRadius (W + A + B + C) r ∧ InRadius (W + A - B - C) s ∧
    InRadius (W - A + B - C) t ∧ InRadius (W - A - B + C) u

/-- Twice the traceless part of a qubit matrix. -/
def contrast : HermitianMat Qubit ℂ →ₗ[ℝ] HermitianMat Qubit ℂ where
  toFun T := (2 : ℝ) • T - T.trace • (1 : HermitianMat Qubit ℂ)
  map_add' T U := by rw [HermitianMat.trace_add]; module
  map_smul' r T := by
    simp only [HermitianMat.trace_smul, RingHom.id_apply]
    module

lemma contrast_noisy (ha : A.trace = 0) :
    contrast (noisy A 1 true - noisy A 1 false) = A := by
  have he : noisy A 1 true - noisy A 1 false = (1 / 2 : ℝ) • A := by
    simp [noisy, signedCoord]
    module
  rw [he, map_smul]
  change (1 / 2 : ℝ) • ((2 : ℝ) • A - A.trace • (1 : HermitianMat Qubit ℂ)) = A
  rw [ha]
  module

lemma opposite_radius {G H : HermitianMat Qubit ℂ} (hg : 0 ≤ G) (hh : 0 ≤ H) :
    InRadius ((4 : ℝ) • contrast (G - H)) (4 * (G.trace + H.trace)) := by
  have hp (T U : HermitianMat Qubit ℂ) (ht : 0 ≤ T) (hu : 0 ≤ U) :
      0 ≤ (8 : ℝ) • (T + (U.trace • (1 : HermitianMat Qubit ℂ) - U)) :=
    smul_nonneg (by norm_num) (add_nonneg ht (sub_nonneg.mpr (HermitianMat.le_trace_smul_one hu)))
  have he : contrast (G - H) =
      (2 : ℝ) • (G - H) - (G.trace - H.trace) • (1 : HermitianMat Qubit ℂ) := by
    rw [← HermitianMat.trace_sub]
    rfl
  rw [he]
  constructor
  · exact (hp G H hg hh).trans_eq (by module)
  · exact (hp H G hh hg).trans_eq (by module)

/-! ## B. Necessary conditions -/

lemma center_of_cube (ha : A.trace = 0) (hb : B.trace = 0) (hc : C.trace = 0)
    (h : JointCube (noisy A 1) (noisy B 1) (noisy C 1)) : FitsCenter A B C := by
  obtain ⟨J, hj, hx, hy, hz⟩ := h
  let p := contrast (J true true true - J false false false)
  let q := contrast (J true false false - J false true true)
  let v := contrast (J false true false - J true false true)
  let w := contrast (J false false true - J true true false)
  have hA : A = p + q - v - w := by
    calc
      _ = contrast (noisy A 1 true - noisy A 1 false) := (contrast_noisy ha).symm
      _ = _ := by
        rw [← hx, ← hx]
        simp only [p, q, v, w, map_add, map_sub]
        module
  have hB : B = p - q + v - w := by
    calc
      _ = contrast (noisy B 1 true - noisy B 1 false) := (contrast_noisy hb).symm
      _ = _ := by
        rw [← hy, ← hy]
        simp only [p, q, v, w, map_add, map_sub]
        module
  have hC : C = p - q - v + w := by
    calc
      _ = contrast (noisy C 1 true - noisy C 1 false) := (contrast_noisy hc).symm
      _ = _ := by
        rw [← hz, ← hz]
        simp only [p, q, v, w, map_add, map_sub]
        module
  have ht := noisy_total A 1
  rw [Fintype.sum_bool, ← hx, ← hx] at ht
  have he := congrArg HermitianMat.trace ht
  simp only [HermitianMat.trace_add, MState.tr] at he
  rw [hA, hB, hC]
  refine ⟨p + q + v + w,
    4 * ((J true true true).trace + (J false false false).trace),
    4 * ((J true false false).trace + (J false true true).trace),
    4 * ((J false true false).trace + (J true false true).trace),
    4 * ((J false false true).trace + (J true true false).trace), ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · rw [show p + q + v + w + (p + q - v - w) + (p - q + v - w) + (p - q - v + w) =
        (4 : ℝ) • p by module]
    exact opposite_radius (hj true true true) (hj false false false)
  · rw [show p + q + v + w + (p + q - v - w) - (p - q + v - w) - (p - q - v + w) =
        (4 : ℝ) • q by module]
    exact opposite_radius (hj true false false) (hj false true true)
  · rw [show p + q + v + w - (p + q - v - w) + (p - q + v - w) - (p - q - v + w) =
        (4 : ℝ) • v by module]
    exact opposite_radius (hj false true false) (hj true false true)
  · rw [show p + q + v + w - (p + q - v - w) - (p - q + v - w) + (p - q - v + w) =
        (4 : ℝ) • w by module]
    exact opposite_radius (hj false false true) (hj true true false)

/-! ## C. Reconstruction -/

/-- Opposite vertices have opposite displacements from the same scalar matrix. -/
def centerTable (A B C W : HermitianMat Qubit ℂ) (r s t u : ℝ) :
    Bool → Bool → Bool → HermitianMat Qubit ℂ
  | true, true, true => (1 / 16 : ℝ) • (r • (1 : HermitianMat Qubit ℂ) + (W + A + B + C))
  | false, false, false => (1 / 16 : ℝ) • (r • (1 : HermitianMat Qubit ℂ) - (W + A + B + C))
  | true, false, false => (1 / 16 : ℝ) • (s • (1 : HermitianMat Qubit ℂ) + (W + A - B - C))
  | false, true, true => (1 / 16 : ℝ) • (s • (1 : HermitianMat Qubit ℂ) - (W + A - B - C))
  | false, true, false => (1 / 16 : ℝ) • (t • (1 : HermitianMat Qubit ℂ) + (W - A + B - C))
  | true, false, true => (1 / 16 : ℝ) • (t • (1 : HermitianMat Qubit ℂ) - (W - A + B - C))
  | false, false, true => (1 / 16 : ℝ) • (u • (1 : HermitianMat Qubit ℂ) + (W - A - B + C))
  | true, true, false => (1 / 16 : ℝ) • (u • (1 : HermitianMat Qubit ℂ) - (W - A - B + C))

lemma cube_of_center (h : FitsCenter A B C) :
    JointCube (noisy A 1) (noisy B 1) (noisy C 1) := by
  obtain ⟨W, r, s, t, u, he, hr, hs, ht, hu⟩ := h
  have hz : (0 : ℝ) ≤ 1 / 16 := by norm_num
  have hv : u = 4 - (r + s + t) := by linarith
  refine ⟨centerTable A B C W r s t u, ?_, ?_, ?_, ?_⟩
  · intro i j k
    cases i <;> cases j <;> cases k
    · exact smul_nonneg hz hr.2
    · exact smul_nonneg hz hu.1
    · exact smul_nonneg hz ht.1
    · exact smul_nonneg hz hs.2
    · exact smul_nonneg hz hs.1
    · exact smul_nonneg hz ht.2
    · exact smul_nonneg hz hu.2
    · exact smul_nonneg hz hr.1
  · intro i
    cases i <;> simp [centerTable, noisy, signedCoord, hv] <;> module
  · intro j
    cases j <;> simp [centerTable, noisy, signedCoord, hv] <;> module
  · intro k
    cases k <;> simp [centerTable, noisy, signedCoord, hv] <;> module

/-- Exact three-setting test. The matrices already include the three visibility factors. -/
lemma triple_center_iff (ha : A.trace = 0) (hb : B.trace = 0) (hc : C.trace = 0) :
    (∃ (I : Type) (_ : Fintype I), HiddenTriple I (noisy A 1) (noisy B 1) (noisy C 1)) ↔
      FitsCenter A B C := by
  constructor
  · rintro ⟨I, inst, model⟩
    exact center_of_cube ha hb hc (cube_of_hidden model)
  · intro h
    refine ⟨Bool × Bool × Bool, inferInstance, hidden_of_cube (cube_of_center h) ?_⟩
    rw [← Fintype.sum_bool (noisy A 1), noisy_total, MState.tr]

lemma scaled_noisy (T : HermitianMat Qubit ℂ) (a : ℝ) : noisy (a • T) 1 = noisy T a := by
  funext i
  cases i <;> simp [noisy, signedCoord]

/-- Independent attenuations on arbitrary, possibly dependent directions. -/
lemma triple_angles_iff (ha : A.trace = 0) (hb : B.trace = 0) (hc : C.trace = 0) (a b c : ℝ) :
    (∃ (I : Type) (_ : Fintype I), HiddenTriple I (noisy A a) (noisy B b) (noisy C c)) ↔
      FitsCenter (a • A) (b • B) (c • C) := by
  rw [← scaled_noisy A a, ← scaled_noisy B b, ← scaled_noisy C c]
  exact triple_center_iff (by rw [HermitianMat.trace_smul, ha, mul_zero])
    (by rw [HermitianMat.trace_smul, hb, mul_zero])
    (by rw [HermitianMat.trace_smul, hc, mul_zero])

end Steering
