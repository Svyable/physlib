/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import PhyslibAlpha.Relativity.General.Metrics.Linearized.TidalRealization
public import PhyslibAlpha.Relativity.General.Metrics.Linearized.TidalRecovery

/-!
# The minimum number of linear tidal channels

Five scalar linear measurements suffice for the electric vacuum tidal block, and every
fixed linear instrument with fewer outputs misses a nonzero constant vacuum tide.

## i. Overview

The five-channel decoder embeds the reading space into tidal blocks. Each image is
realized by one quadratic vacuum solution throughout spacetime. Composing a proposed
instrument with the decoder therefore gives a linear map out of a five-dimensional
space. A nonzero kernel vector gives a vacuum tide invisible at every point.

The result concerns fixed linear functions of pointwise block entries in one frame.
It imposes no noise model and makes no global decay assumption.

## ii. Key results

- `exists_vacuum_channels` realizes any five readings simultaneously.
- `exists_vacuum_missing_channel` makes one omitted reading arbitrary.
- `exists_invisible_vacuum_tide` treats every instrument with fewer than five linear channels.

## iii. Table of contents

- A. Independent channels
- B. Universal lower bound

## iv. References

* The inverse and the vacuum witnesses are constructed in `TidalRecovery` and
  `TidalRealization`.
-/

@[expose] public section

namespace GeneralRelativity.Metrics.Linearized

/-!
## A. Independent channels
-/

/-- Every five-tuple is realized everywhere by one linearized vacuum perturbation. -/
lemma exists_vacuum_channels (y : Fin 5 → ℝ) :
    ∃ P : MetricPerturbation 3, (∀ x, P.IsC2At x) ∧ linearizedEinsteinVacuum P ∧
      ∀ x, tidalChannels (tidalBlock P x) = y := by
  obtain ⟨P, hP, hv, he⟩ := exists_constant_vacuum_tides (tidalDecode y)
    (tidalDecode_symm y) (tidalDecode_trace y)
  exact ⟨P, hP, hv, fun x => by rw [he x, tidalChannels_decode]⟩

/-- Fix any four readings and prescribe the missing one independently. -/
lemma exists_vacuum_missing_channel (y : Fin 5 → ℝ) (m : Fin 5) (r : ℝ) :
    ∃ P : MetricPerturbation 3, (∀ x, P.IsC2At x) ∧ linearizedEinsteinVacuum P ∧
      ∀ x, tidalChannels (tidalBlock P x) m = r ∧
        ∀ k, k ≠ m → tidalChannels (tidalBlock P x) k = y k := by
  obtain ⟨P, hP, hv, he⟩ := exists_vacuum_channels (fun k => if k = m then r else y k)
  refine ⟨P, hP, hv, fun x => ?_⟩
  rw [he x]
  exact ⟨ite_eq_left rfl, fun _ hk => ite_eq_right hk⟩

/-!
## B. Universal lower bound
-/

/-- The five ideal channels as a linear instrument. -/
noncomputable def tidalInstrument : (Fin 3 → Fin 3 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun := tidalChannels
  map_add' A B := by
    funext i
    fin_cases i <;> simp [tidalChannels] <;> ring
  map_smul' c A := by
    funext i
    fin_cases i <;> simp [tidalChannels] <;> ring

private noncomputable def decoder : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 3 → Fin 3 → ℝ) where
  toFun := tidalDecode
  map_add' u v := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [tidalDecode] <;> ring
  map_smul' c u := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [tidalDecode] <;> ring

private lemma blind_direction {n : ℕ} (hn : n < 5) (L : (Fin 5 → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    ∃ y, y ≠ 0 ∧ L y = 0 := by
  by_contra h
  have hi : Function.Injective L := by
    intro u v he
    by_contra hne
    exact h ⟨u - v, sub_ne_zero.mpr hne, by rw [map_sub, he, sub_self]⟩
  have hd := LinearMap.finrank_le_finrank_of_injective hi
  simp only [Module.finrank_pi, Fintype.card_fin] at hd
  exact (Nat.not_le.mpr hn) hd

/-- Every fixed linear instrument with fewer than five channels has the same output on
a nonzero constant vacuum tide as on zero, at every spacetime point. -/
lemma exists_invisible_vacuum_tide {n : ℕ} (hn : n < 5)
    (L : (Fin 3 → Fin 3 → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    ∃ P : MetricPerturbation 3, (∀ x, P.IsC2At x) ∧ linearizedEinsteinVacuum P ∧
      ∃ T : Fin 3 → Fin 3 → ℝ, T ≠ 0 ∧ L T = 0 ∧ ∀ x, tidalBlock P x = T := by
  obtain ⟨y, hy, hL⟩ := blind_direction hn (L.comp decoder)
  obtain ⟨P, hP, hv, he⟩ := exists_constant_vacuum_tides (tidalDecode y)
    (tidalDecode_symm y) (tidalDecode_trace y)
  refine ⟨P, hP, hv, tidalDecode y, ?_, hL, he⟩
  intro hz
  apply hy
  calc
    y = tidalInstrument (tidalDecode y) := (tidalChannels_decode y).symm
    _ = 0 := by rw [hz, map_zero]

end GeneralRelativity.Metrics.Linearized
