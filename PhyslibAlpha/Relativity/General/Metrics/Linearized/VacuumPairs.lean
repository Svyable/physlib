/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Linearized.TidalRecovery
public import PhyslibAlpha.Relativity.General.Metrics.Linearized.VacuumCurvature

/-!
# Curvature in oriented pairs

Three time-space pairs and three cyclic spatial pairs encode the lowered curvature.

## i. Overview

Use the ordered spatial pairs (1,2), (2,0), (0,1) for axes 0, 1, 2. The blocks are
the negative electric block, a mixed block and its transpose, and a spatial block.
Explicit Ricci contractions will turn the field equations into constraints on these blocks.

## ii. Key results

- `loweredCurvature_blocks` reconstructs every component before imposing a field equation.
- `ricciBlocks_space` computes the spatial part of the contraction.

## iii. Table of contents

- A. Oriented pairs
- B. Block decomposition
- C. Ricci contraction

## iv. References

* Algebraic consequences of the pair symmetries in `VacuumCurvature`.
-/

@[expose] public section

namespace GeneralRelativity.Metrics.Linearized

/-- Indices in one time and three spatial dimensions. -/
abbrev FrameIndex := Fin 1 ⊕ Fin 3

/-- Array of covariant curvature components in a fixed frame. -/
abbrev CurvatureArray := FrameIndex → FrameIndex → FrameIndex → FrameIndex → ℝ

/-- A spatial block in the oriented pair representation. -/
abbrev SpatialBlock := Fin 3 → Fin 3 → ℝ

local notation "τ" => (Sum.inl 0 : FrameIndex)
local notation "sp" => (Sum.inr : Fin 3 → FrameIndex)

/-!
## A. Oriented pairs
-/

/-- Fill an alternating array from its three time-space and three spatial values. -/
noncomputable def pairFill (u v : Fin 3 → ℝ) : FrameIndex → FrameIndex → ℝ
  | .inl _, .inl _ => 0
  | .inl _, .inr j => u j
  | .inr i, .inl _ => -u i
  | .inr i, .inr j => ![![0, v 2, -v 1], ![-v 2, 0, v 0], ![v 1, -v 0, 0]] i j

private lemma recoverPair {f : FrameIndex → FrameIndex → ℝ} (h : ∀ a b, f a b = -f b a)
    (a b : FrameIndex) :
    f a b = pairFill (fun i => f τ (sp i)) (fun i => f (sp (i + 1)) (sp (i + 2))) a b := by
  have hz (i : FrameIndex) : f i i = 0 := by linarith only [h i i]
  rcases a with t | i <;> rcases b with u | j
  · rw [Subsingleton.elim t u, hz]
    rfl
  · rw [Subsingleton.elim t 0]
    rfl
  · rw [Subsingleton.elim u 0]
    exact h _ _
  · fin_cases i <;> fin_cases j <;> first | rfl | exact hz _ | exact h _ _

/-!
## B. Block decomposition
-/

/-- Magnetic block with spatial orientation (0,1,2) and time in the first slot. -/
noncomputable def magneticBlock (R : CurvatureArray) (i j : Fin 3) : ℝ :=
  R τ (sp i) (sp (j + 1)) (sp (j + 2))

/-- Both curvature pairs restricted to the cyclic spatial pairs. -/
noncomputable def spatialCurvature (R : CurvatureArray) (i j : Fin 3) : ℝ :=
  R (sp (i + 1)) (sp (i + 2)) (sp (j + 1)) (sp (j + 2))

/-- Assemble the four pair blocks. The minus sign converts the raised electric index. -/
noncomputable def curvatureBlocks (E B S : SpatialBlock) (a b c e : FrameIndex) : ℝ :=
  pairFill (fun i => pairFill (fun j => -E i j) (B i) c e)
    (fun i => pairFill (fun j => B j i) (S i) c e) a b

variable {P : MetricPerturbation 3} {x : SpaceTime 3}

/-- The time-time pair entries have the opposite sign to the electric tidal block. -/
lemma loweredCurvature_electric (h : P.IsC2At x) (i j : Fin 3) :
    loweredCurvature P x τ (sp i) τ (sp j) = -tidalBlock P x i j := by
  rw [loweredCurvature_first h, loweredCurvature_last P x (sp i) τ τ (sp j), neg_neg]
  simp [loweredCurvature, tidalBlock]

/-- Reconstruction from the three spatial arrays for a general smooth perturbation. -/
lemma loweredCurvature_blocks (h : P.IsC2At x) :
    loweredCurvature P x = curvatureBlocks (tidalBlock P x)
      (magneticBlock (loweredCurvature P x)) (spatialCurvature (loweredCurvature P x)) := by
  funext a b c e
  have hrow (i : Fin 3) : loweredCurvature P x τ (sp i) c e =
      pairFill (fun j => -tidalBlock P x i j) (magneticBlock (loweredCurvature P x) i) c e := by
    have hr := recoverPair (loweredCurvature_last P x τ (sp i)) c e
    simp only [loweredCurvature_electric h] at hr
    exact hr
  have hcol (i : Fin 3) : loweredCurvature P x (sp (i + 1)) (sp (i + 2)) c e =
      pairFill (fun j => magneticBlock (loweredCurvature P x) j i)
        (spatialCurvature (loweredCurvature P x) i) c e := by
    have hc (j : Fin 3) : loweredCurvature P x (sp (i + 1)) (sp (i + 2)) τ (sp j) =
        magneticBlock (loweredCurvature P x) j i := loweredCurvature_exchange h _ _ _ _
    have hr := recoverPair (loweredCurvature_last P x (sp (i + 1)) (sp (i + 2))) c e
    simp only [hc] at hr
    exact hr
  exact (recoverPair (f := fun l r => loweredCurvature P x l r c e)
    (fun l r => loweredCurvature_first h l r c e) a b).trans
      (by simp only [hrow, hcol, curvatureBlocks])

/-!
## C. Ricci contraction
-/

/-- Contract the first and third slots with the inverse flat metric. -/
noncomputable def frameRicci (R : CurvatureArray) (a b : FrameIndex) : ℝ :=
  R τ a τ b - ∑ i : Fin 3, R (sp i) a (sp i) b

lemma frameRicci_lowered (P : MetricPerturbation 3) (x : SpaceTime 3) (a b : FrameIndex) :
    frameRicci (loweredCurvature P x) a b = linearizedRicci P x a b := by
  rw [linearizedRicci, Fintype.sum_sum_type, Fin.sum_univ_one]
  simp [frameRicci, loweredCurvature]

variable (E B S : SpatialBlock)

lemma ricciBlocks_time : frameRicci (curvatureBlocks E B S) τ τ = ∑ i, E i i := by
  simp [frameRicci, curvatureBlocks, pairFill]

lemma ricciBlocks_mixed (i : Fin 3) :
    frameRicci (curvatureBlocks E B S) τ (sp i) =
      B (i + 2) (i + 1) - B (i + 1) (i + 2) := by
  fin_cases i <;> simp [frameRicci, curvatureBlocks, pairFill, Fin.sum_univ_succ] <;> ring

lemma ricciBlocks_mixed_rev (i : Fin 3) :
    frameRicci (curvatureBlocks E B S) (sp i) τ =
      B (i + 2) (i + 1) - B (i + 1) (i + 2) := by
  fin_cases i <;> simp [frameRicci, curvatureBlocks, pairFill, Fin.sum_univ_succ] <;> ring

/-- The spatial Ricci equation determines the purely spatial curvature. -/
lemma ricciBlocks_space (i j : Fin 3) :
    frameRicci (curvatureBlocks E B S) (sp i) (sp j) =
      S j i - E i j - (if i = j then ∑ k, S k k else 0) := by
  fin_cases i <;> fin_cases j <;>
    simp [frameRicci, curvatureBlocks, pairFill, Fin.sum_univ_succ] <;> ring

end GeneralRelativity.Metrics.Linearized
