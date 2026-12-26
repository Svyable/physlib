/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Linearized.VacuumRecovery

/-!
# Ricci-flat curvature in an orthonormal frame

Ten readings reconstruct exact vacuum curvature at one event.

## i. Overview

Only the algebraic curvature identities and zero Ricci contraction enter the proof.
In particular the input can be the full Riemann tensor in an orthonormal tetrad of
signature (+---). The result needs neither a metric perturbation nor a weak-field limit.

## ii. Key results

- `vacuumFrame_decode` recovers every component in the given frame.
- `vacuumFrame_identifiable` gives uniqueness from equal data.

## iii. Table of contents

- A. Frame identities
- B. Elimination of the Ricci contraction

## iv. References

* Direct derivation using the component conventions in the imported modules.
-/

@[expose] public section

namespace GeneralRelativity.Metrics.Linearized

open scoped SpaceTime

local notation "τ" => (Sum.inl 0 : FrameIndex)
local notation "sp" => (Sum.inr : Fin 3 → FrameIndex)

/-!
## A. Frame identities
-/

/-- Pointwise vacuum identities for covariant curvature in an orthonormal frame. -/
structure VacuumFrame (R : CurvatureArray) : Prop where
  /-- Antisymmetry in the last pair. -/
  skew : ∀ a b c e, R a b c e = -R a b e c
  /-- Exchange of index pairs. -/
  swap : ∀ a b c e, R a b c e = R c e a b
  /-- Algebraic Bianchi identity. -/
  cyclic : ∀ a b c e, R a b c e + R a c e b + R a e b c = 0
  /-- Ricci flatness in signature (+---). -/
  ricci : ∀ a b, frameRicci R a b = 0

/-- The linearized vacuum theory supplies examples of this frame interface. -/
lemma vacuumFrame_linearized {P : MetricPerturbation 3} {x : SpaceTime 3} (h : P.IsC2At x)
    (hv : linearizedEinsteinVacuum P) : VacuumFrame (loweredCurvature P x) where
  skew := loweredCurvature_last P x
  swap := loweredCurvature_exchange h
  cyclic := loweredCurvature_cyclic P x
  ricci a b := by rw [frameRicci_lowered, hv.ricci_eq_zero]

/-- Electric block with the first spatial index raised. -/
noncomputable def frameElectric (R : CurvatureArray) : SpatialBlock :=
  fun i j => -R τ (sp i) τ (sp j)

variable {R : CurvatureArray}

private lemma framePair {f : FrameIndex → FrameIndex → ℝ} (h : ∀ a b, f a b = -f b a)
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

private lemma frame_split (h : VacuumFrame R) :
    R = curvatureBlocks (frameElectric R) (magneticBlock R) (spatialCurvature R) := by
  funext a b c e
  have ha (l r : FrameIndex) : R l r c e = -R r l c e := by
    rw [h.swap l r c e, h.skew c e l r, h.swap c e r l]
  have hr (i : Fin 3) : R τ (sp i) c e =
      pairFill (fun j => -frameElectric R i j) (magneticBlock R i) c e := by
    simp only [frameElectric, neg_neg]
    exact framePair (h.skew τ (sp i)) c e
  have hs (i : Fin 3) : R (sp (i + 1)) (sp (i + 2)) c e =
      pairFill (fun j => magneticBlock R j i) (spatialCurvature R i) c e := by
    have hc (j : Fin 3) : R (sp (i + 1)) (sp (i + 2)) τ (sp j) =
        magneticBlock R j i := h.swap _ _ _ _
    have hp := framePair (h.skew (sp (i + 1)) (sp (i + 2))) c e
    simp only [hc] at hp
    exact hp
  exact (framePair (f := fun l r => R l r c e) ha a b).trans
    (by simp only [hr, hs, curvatureBlocks])

/-!
## B. Elimination of the Ricci contraction
-/

private lemma contract_frame (h : VacuumFrame R) (a b : FrameIndex) :
    frameRicci (curvatureBlocks (frameElectric R) (magneticBlock R) (spatialCurvature R))
      a b = 0 := by
  rw [← frame_split h, h.ricci]

lemma frameElectric_symm (h : VacuumFrame R) (i j : Fin 3) :
    frameElectric R i j = frameElectric R j i :=
  congrArg Neg.neg (h.swap τ (sp i) τ (sp j))

lemma frameMagnetic_symm (h : VacuumFrame R) (i j : Fin 3) :
    magneticBlock R i j = magneticBlock R j i := by
  have hm (k : Fin 3) := contract_frame h τ (sp k)
  simp only [ricciBlocks_mixed, sub_eq_zero] at hm
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact hm 0 | exact hm 1 | exact hm 2 |
      exact (hm 0).symm | exact (hm 1).symm | exact (hm 2).symm

lemma frameElectric_trace (h : VacuumFrame R) : ∑ i, frameElectric R i i = 0 := by
  rw [← ricciBlocks_time (frameElectric R) (magneticBlock R) (spatialCurvature R)]
  exact contract_frame h _ _

lemma frameMagnetic_trace (h : VacuumFrame R) : ∑ i, magneticBlock R i i = 0 := by
  rw [Fin.sum_univ_three]
  exact h.cyclic τ (sp 0) (sp 1) (sp 2)

/-- The six spatial Ricci conditions determine the spatial block. -/
lemma frameSpatial_eq (h : VacuumFrame R) : spatialCurvature R = frameElectric R := by
  let S := spatialCurvature R
  have he (i j : Fin 3) :
      S j i - frameElectric R i j - (if i = j then ∑ k, S k k else 0) = 0 := by
    rw [← ricciBlocks_space (frameElectric R) (magneticBlock R) S]
    exact contract_frame h _ _
  have hd (i : Fin 3) : S i i - frameElectric R i i - (∑ k, S k k) = 0 := by
    simpa using he i i
  have ht : ∑ k, S k k = 0 := by
    have hh := frameElectric_trace h
    rw [Fin.sum_univ_three] at hh
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_three] at hd
    linarith only [hh, hd 0, hd 1, hd 2]
  funext i j
  have hij := he j i
  rw [ht, ite_self, sub_zero, sub_eq_zero, frameElectric_symm h j i] at hij
  exact hij

/-- Exact reconstruction in a vacuum tetrad, with no perturbative assumption. -/
lemma vacuumFrame_decode (h : VacuumFrame R) : vacuumDecode (vacuumRead R) = R := by
  change curvatureBlocks (tidalDecode (tidalChannels (frameElectric R)))
    (tidalDecode (tidalChannels (magneticBlock R)))
    (tidalDecode (tidalChannels (frameElectric R))) = R
  rw [tidalDecode_channels (frameElectric_symm h) (frameElectric_trace h),
    tidalDecode_channels (frameMagnetic_symm h) (frameMagnetic_trace h)]
  have hs := frame_split h
  rw [frameSpatial_eq h] at hs
  exact hs.symm

/-- Two vacuum tensors agree exactly when their ten measurements agree. -/
lemma vacuumFrame_identifiable {S : CurvatureArray} (h : VacuumFrame R) (k : VacuumFrame S) :
    vacuumRead R = vacuumRead S ↔ R = S := by
  refine ⟨fun he => ?_, congrArg vacuumRead⟩
  exact (vacuumFrame_decode h).symm.trans ((congrArg vacuumDecode he).trans (vacuumFrame_decode k))

end GeneralRelativity.Metrics.Linearized
