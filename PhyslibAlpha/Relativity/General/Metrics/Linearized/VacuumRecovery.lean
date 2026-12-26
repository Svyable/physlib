/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Linearized.VacuumPairs

/-!
# Ten-channel vacuum curvature reconstruction

Two five-channel readings determine the full four-dimensional linearized vacuum curvature.

## i. Overview

The cyclic identity removes the magnetic trace. The mixed Ricci equations enforce
magnetic symmetry and the spatial equations identify the spatial block with the electric
one. Thus both blocks admit the same five-channel decoder in the chosen frame.

## ii. Key results

- `magneticBlock_symm` and `magneticBlock_trace` justify the magnetic decoder.
- `vacuumDecode_exact` recovers all four-index components at once.

## iii. Table of contents

- A. Constraints on the blocks
- B. Exact recovery

## iv. References

* Contraction of the oriented pairs in `VacuumPairs`.
-/

@[expose] public section

namespace GeneralRelativity.Metrics.Linearized

local notation "τ" => (Sum.inl 0 : FrameIndex)
local notation "sp" => (Sum.inr : Fin 3 → FrameIndex)

variable {P : MetricPerturbation 3} {x : SpaceTime 3}

/-!
## A. Constraints on the blocks
-/

/-- The magnetic trace vanishes even in the presence of sources. -/
lemma magneticBlock_trace (P : MetricPerturbation 3) (x : SpaceTime 3) :
    ∑ i, magneticBlock (loweredCurvature P x) i i = 0 := by
  rw [Fin.sum_univ_three]
  exact loweredCurvature_cyclic P x τ (sp 0) (sp 1) (sp 2)

private lemma vacuum_contract (h : P.IsC2At x) (hv : linearizedEinsteinVacuum P)
    (a b : FrameIndex) :
    frameRicci (curvatureBlocks (tidalBlock P x) (magneticBlock (loweredCurvature P x))
      (spatialCurvature (loweredCurvature P x))) a b = 0 := by
  rw [← loweredCurvature_blocks h, frameRicci_lowered, hv.ricci_eq_zero]

/-- The three mixed Ricci equations eliminate the antisymmetric magnetic part. -/
lemma magneticBlock_symm (h : P.IsC2At x) (hv : linearizedEinsteinVacuum P) (i j : Fin 3) :
    magneticBlock (loweredCurvature P x) i j = magneticBlock (loweredCurvature P x) j i := by
  have hm (k : Fin 3) := vacuum_contract h hv τ (sp k)
  simp only [ricciBlocks_mixed, sub_eq_zero] at hm
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact hm 0 | exact hm 1 | exact hm 2 |
      exact (hm 0).symm | exact (hm 1).symm | exact (hm 2).symm

/-- The spatial block equals the raised electric block with our signature and orientation. -/
lemma spatialCurvature_eq_tidal (h : P.IsC2At x) (hv : linearizedEinsteinVacuum P) :
    spatialCurvature (loweredCurvature P x) = tidalBlock P x := by
  let S := spatialCurvature (loweredCurvature P x)
  have he (i j : Fin 3) :
      S j i - tidalBlock P x i j - (if i = j then ∑ k, S k k else 0) = 0 := by
    rw [← ricciBlocks_space (tidalBlock P x) (magneticBlock (loweredCurvature P x)) S]
    exact vacuum_contract h hv _ _
  have hd (i : Fin 3) : S i i - tidalBlock P x i i - (∑ k, S k k) = 0 := by
    simpa using he i i
  have ht : ∑ k, S k k = 0 := by
    have hh := hv.tidal_trace x
    rw [Fin.sum_univ_three] at hh
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_three] at hd
    linarith only [hh, hd 0, hd 1, hd 2]
  funext i j
  have hij := he j i
  rw [ht, ite_self, sub_zero, sub_eq_zero, tidalBlock_symm h j i] at hij
  exact hij

/-- In the reverse direction two symmetric trace-free blocks have zero contraction. -/
lemma frameRicci_vacuum_blocks {E B : SpatialBlock} (hs : ∀ i j, E i j = E j i)
    (ht : ∑ i, E i i = 0) (hb : ∀ i j, B i j = B j i) (a b : FrameIndex) :
    frameRicci (curvatureBlocks E B E) a b = 0 := by
  rcases a with t | i <;> rcases b with u | j
  · rw [Subsingleton.elim t 0, Subsingleton.elim u 0, ricciBlocks_time, ht]
  · rw [Subsingleton.elim t 0, ricciBlocks_mixed, sub_eq_zero]
    exact hb _ _
  · rw [Subsingleton.elim u 0, ricciBlocks_mixed_rev, sub_eq_zero]
    exact hb _ _
  · rw [ricciBlocks_space, ht, ite_self, hs j i, sub_self, sub_zero]

/-!
## B. Exact recovery
-/

/-- A pair of five-channel records in one frame. -/
abbrev VacuumReadings := (Fin 5 → ℝ) × (Fin 5 → ℝ)

/-- Electric and magnetic contrasts and shears of an all-lowered array. -/
noncomputable def vacuumRead (R : CurvatureArray) : VacuumReadings :=
  (tidalChannels (fun i j => -R τ (sp i) τ (sp j)), tidalChannels (magneticBlock R))

/-- Decode all components using only the two five-channel records. -/
noncomputable def vacuumDecode (y : VacuumReadings) : CurvatureArray :=
  curvatureBlocks (tidalDecode y.1) (tidalDecode y.2) (tidalDecode y.1)

/-- Exact recovery of every component from ten real numbers. -/
lemma vacuumDecode_exact (h : P.IsC2At x) (hv : linearizedEinsteinVacuum P) :
    vacuumDecode (vacuumRead (loweredCurvature P x)) = loweredCurvature P x := by
  have hb := tidalDecode_channels (magneticBlock_symm h hv) (magneticBlock_trace P x)
  simp only [vacuumDecode, vacuumRead, loweredCurvature_electric h, neg_neg,
    tidalDecode_vacuum h hv, hb]
  have hh := loweredCurvature_blocks h
  rw [spatialCurvature_eq_tidal h hv] at hh
  exact hh.symm

/-- Raising the first index returns the components used by the library. -/
lemma vacuumDecode_riemann (h : P.IsC2At x) (hv : linearizedEinsteinVacuum P)
    (a b c e : FrameIndex) :
    linearizedRiemann P x a b c e =
      minkowskiMatrix a a * vacuumDecode (vacuumRead (loweredCurvature P x)) a b c e := by
  rw [vacuumDecode_exact h hv, ← raise_loweredCurvature]

end GeneralRelativity.Metrics.Linearized
