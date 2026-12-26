/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Tactic.FinCases
public import PhyslibAlpha.Relativity.General.Metrics.Linearized.TidalBlock

/-!
# Five-channel tidal reconstruction

Two diagonal differences and three shear components recover the vacuum tidal block.

## i. Overview

The idealized channels are pointwise components in a fixed spatial frame. Subtracting
the third diagonal from each of the first two removes an unknown common offset. In
vacuum the trace supplies the missing information. The inverse has sharp entrywise
error factor one for independent bounded channel errors.

## ii. Key results

- `tidalDecode_vacuum` reconstructs the electric tidal block from five measurements.
- `tidalDecode_error` bounds the error of every recovered entry.
- `tidalDecode_sharp` attains the bound on a diagonal entry.

## iii. Table of contents

- A. Channels and the inverse
- B. Stability under channel errors

## iv. References

* Algebraic inversion of the symmetry and trace identities in `TidalBlock`.
-/

@[expose] public section

namespace GeneralRelativity.Metrics.Linearized

/-!
## A. Channels and the inverse
-/

/-- Two diagonal contrasts relative to axis 2 followed by the three upper shear entries. -/
noncomputable def tidalChannels (T : Fin 3 → Fin 3 → ℝ) : Fin 5 → ℝ :=
  ![T 0 0 - T 2 2, T 1 1 - T 2 2, T 0 1, T 0 2, T 1 2]

/-- The unique symmetric trace-free block with the specified five readings. -/
noncomputable def tidalDecode (y : Fin 5 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![(2 * y 0 - y 1) / 3, y 2, y 3],
    ![y 2, (2 * y 1 - y 0) / 3, y 4],
    ![y 3, y 4, -(y 0 + y 1) / 3]]

lemma tidalDecode_symm (y : Fin 5 → ℝ) (i j : Fin 3) :
    tidalDecode y i j = tidalDecode y j i := by
  fin_cases i <;> fin_cases j <;> rfl

lemma tidalDecode_trace (y : Fin 5 → ℝ) : ∑ i, tidalDecode y i i = 0 := by
  simp [Fin.sum_univ_succ, tidalDecode]
  ring

/-- Every five-tuple is consistent with the decoder's symmetry and trace constraints. -/
lemma tidalChannels_decode (y : Fin 5 → ℝ) : tidalChannels (tidalDecode y) = y := by
  funext i
  fin_cases i <;> simp [tidalChannels, tidalDecode] <;> ring

/-- Exact decoding on the symmetric trace-free subspace. -/
lemma tidalDecode_channels {T : Fin 3 → Fin 3 → ℝ} (hs : ∀ i j, T i j = T j i)
    (ht : ∑ i, T i i = 0) : tidalDecode (tidalChannels T) = T := by
  simp [Fin.sum_univ_succ] at ht
  funext i j
  fin_cases i <;> fin_cases j <;> simp [tidalChannels, tidalDecode] <;>
    linarith only [ht, hs 0 1, hs 0 2, hs 1 2]

/-- The linearized vacuum equations supply the trace used by the decoder. -/
lemma tidalDecode_vacuum {P : MetricPerturbation 3} {x : SpaceTime 3}
    (h : P.IsC2At x) (hv : linearizedEinsteinVacuum P) :
    tidalDecode (tidalChannels (tidalBlock P x)) = tidalBlock P x :=
  tidalDecode_channels (tidalBlock_symm h) (hv.tidal_trace x)

/-- Vacuum fields agree on the electric tidal block exactly when the channels agree. -/
lemma tidalChannels_vacuum_iff {P Q : MetricPerturbation 3} {x : SpaceTime 3}
    (hP : P.IsC2At x) (hQ : Q.IsC2At x)
    (hvP : linearizedEinsteinVacuum P) (hvQ : linearizedEinsteinVacuum Q) :
    tidalChannels (tidalBlock P x) = tidalChannels (tidalBlock Q x) ↔
      tidalBlock P x = tidalBlock Q x := by
  refine ⟨fun he => ?_, congrArg tidalChannels⟩
  simpa only [tidalDecode_vacuum hP hvP, tidalDecode_vacuum hQ hvQ] using
    congrArg tidalDecode he

/-!
## B. Stability under channel errors
-/

/-- If every channel error is at most `ε`, every reconstructed entry error is at most `ε`. -/
lemma tidalDecode_error {y z : Fin 5 → ℝ} {ε : ℝ} (h : ∀ m, |y m - z m| ≤ ε)
    (i j : Fin 3) : |tidalDecode y i j - tidalDecode z i j| ≤ ε := by
  have h0 := abs_le.mp (h 0)
  have h1 := abs_le.mp (h 1)
  fin_cases i <;> fin_cases j <;> simp [tidalDecode] <;>
    first
    | exact h 2
    | exact h 3
    | exact h 4
    | apply abs_le.mpr
      constructor <;> linarith only [h0.1, h0.2, h1.1, h1.2]

/-- Opposite errors on the two contrasts attain the bound on the first diagonal. -/
lemma tidalDecode_sharp (ε : ℝ) (hε : 0 ≤ ε) :
    ∃ y z : Fin 5 → ℝ, (∀ m, |y m - z m| ≤ ε) ∧
      |tidalDecode y 0 0 - tidalDecode z 0 0| = ε := by
  refine ⟨![ε, -ε, 0, 0, 0], fun _ => 0, ?_, ?_⟩
  · intro m
    fin_cases m <;> simp [abs_of_nonneg hε, hε]
  · have he : (2 * ε - -ε) / 3 = ε := by ring
    change |(2 * ε - -ε) / 3 - (2 * (0 : ℝ) - 0) / 3| = ε
    rw [he]
    simp [abs_of_nonneg hε]

end GeneralRelativity.Metrics.Linearized
