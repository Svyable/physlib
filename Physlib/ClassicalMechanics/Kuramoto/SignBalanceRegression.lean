/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.ClassicalMechanics.Kuramoto.SignBalance
public import Physlib.ClassicalMechanics.Kuramoto.OptimalTariffRegression
public import Mathlib.Tactic.FinCases

/-!
# Sign-balance controls

A physical three-chord critical Gram is frustrated. Adding an isolated dominant
block demonstrates why connected support is necessary for the converse.

## i. Overview

The physical signed Gram has norm one and absolute norm four thirds.
The disconnected control has a dominant isolated block of value four
and a frustrated three-vertex projection. Its norm and absolute norm
are both four, although no switching of signs makes all entries nonnegative.

## ii. Key results

- `criticalGram_not_signBalanced`: actual physical frustration.
- `zero_signBalanced`: zero boundary.
- `disconnectedBalance_norm_eq`: zero premium without connectedness.
- `disconnectedBalance_not_signBalanced`: converse falsifier.

## iii. Table of contents

- A. Physical critical Gram
- B. Zero and disconnected controls

## iv. References

The actual physical tangent form is in
`Physlib.ClassicalMechanics.Kuramoto.CriticalGramTransport`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace ClassicalMechanics.KuramotoNetwork

/-!
## A. Physical critical Gram
-/

/-- The physically realized critical Gram is positive semidefinite. -/
lemma criticalGram_posSemidef :
    (criticalNetwork.jointGram criticalPhases criticalDetour).PosSemidef := by
  unfold jointGram
  exact Matrix.posSemidef_self_mul_conjTranspose _

private lemma criticalGram_support_adj
    (c d : criticalNetwork.negativePairs criticalPhases) (hne : c ≠ d) :
    (signedSupportGraph _ criticalGram_posSemidef.isHermitian).Adj c d := by
  refine ⟨hne,?_⟩
  obtain ⟨i,rfl⟩ := criticalChordEquiv.surjective c
  obtain ⟨j,rfl⟩ := criticalChordEquiv.surjective d
  intro hz
  have h := criticalGram_signedProjection i j
  rw [show criticalNetwork.jointGram criticalPhases criticalDetour
    (criticalChordOf i) (criticalChordOf j) = 0 from hz,mul_zero,zero_mul] at h
  fin_cases i <;> fin_cases j <;> norm_num [signedProjectionControl] at h

/-- All three actual chord vertices lie in a single support component. -/
lemma criticalGram_support_connected :
    (signedSupportGraph _ criticalGram_posSemidef.isHermitian).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨criticalChordOf 0,fun c ↦ ?_⟩
  by_cases h : criticalChordOf 0 = c
  · subst c; exact ⟨.nil⟩
  · exact ⟨.cons (criticalGram_support_adj _ _ h) .nil⟩

/-- The actual physical Gram is not sign balanced. -/
lemma criticalGram_not_signBalanced :
    ¬ IsSignBalanced (criticalNetwork.jointGram criticalPhases criticalDetour) := by
  intro h
  have hEq := (norm_eq_abs_iff_signBalanced _ criticalGram_posSemidef
    criticalGram_support_connected).mpr h
  rw [criticalGram_abs_norm_eq,criticalGram_norm_eq_one] at hEq
  norm_num at hEq

/-!
## B. Zero and disconnected controls
-/

/-- Zero is sign balanced, even on an empty or disconnected support. -/
lemma zero_signBalanced (n : Type*) : IsSignBalanced (0 : Matrix n n ℝ) := by
  refine ⟨fun _ ↦ 1,fun _ ↦ Or.inl rfl,fun _ _ ↦ ?_⟩
  simp

/-- A dominant isolated block with a smaller frustrated projection. -/
noncomputable def disconnectedBalanceControl : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j ↦ if i = 0 then (if j = 0 then 4 else 0)
    else if j = 0 then 0 else if i = j then 2/3 else -1/3

private noncomputable def disconnectedBalanceFactor : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j ↦ if i = 0 then (if j = 0 then 2 else 0)
    else if j = 0 then 0 else if i = j then 2/3 else -1/3

/-- The disconnected control is positive semidefinite. -/
lemma disconnectedBalance_posSemidef : disconnectedBalanceControl.PosSemidef := by
  have h : disconnectedBalanceFactor * disconnectedBalanceFactorᴴ =
      disconnectedBalanceControl := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ,
        disconnectedBalanceFactor,disconnectedBalanceControl]
  rw [← h]
  exact Matrix.posSemidef_self_mul_conjTranspose _

private lemma disconnectedBalance_diag (i : Fin 4) :
    0 ≤ disconnectedBalanceControl i i := by
  fin_cases i <;> norm_num [disconnectedBalanceControl]

/-- Its signed and absolute norms coincide at four. -/
lemma disconnectedBalance_norm_eq :
    ‖entrywiseAbsMatrix disconnectedBalanceControl‖ = 4 ∧
      ‖disconnectedBalanceControl‖ = 4 := by
  have habs :
      ‖entrywiseAbsMatrix disconnectedBalanceControl‖ ≤ 4 := by
    have h := optimalRowBound_eq_norm_abs disconnectedBalanceControl
      disconnectedBalance_posSemidef.isHermitian disconnectedBalance_diag
    rw [← h]
    apply csInf_le
    · exact ⟨0,fun _ hmem ↦ hmem.1⟩
    refine ⟨by norm_num,fun _ ↦ 1,fun _ ↦ zero_lt_one,fun i ↦ ?_⟩
    rw [weightedRowTariff,Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    fin_cases i <;> norm_num [disconnectedBalanceControl,Fin.sum_univ_succ]
  have hA := norm_le_norm_entrywiseAbs disconnectedBalanceControl
    disconnectedBalance_posSemidef.isHermitian disconnectedBalance_diag
  let x : Fin 4 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hx : disconnectedBalanceControl *ᵥ x = (4 : ℝ) • x := by
    funext i
    fin_cases i <;> norm_num [disconnectedBalanceControl,x,Matrix.mulVec,dotProduct,
      Fin.sum_univ_succ]
  have hxn : 0 < ‖WithLp.toLp 2 x‖ := by
    apply norm_pos_iff.mpr
    intro h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0) h
    change x 0 = 0 at h0
    norm_num [x] at h0
  have h := disconnectedBalanceControl.l2_opNorm_mulVec x
  rw [hx,WithLp.toLp_smul,norm_smul] at h
  norm_num [Real.norm_eq_abs] at h
  have hlo : (4 : ℝ) ≤ ‖disconnectedBalanceControl‖ :=
    (mul_le_mul_iff_right₀ hxn).mp (by simpa only [mul_comm] using h)
  exact ⟨le_antisymm habs (hlo.trans hA),le_antisymm (hA.trans habs) hlo⟩

/-- Its zero-to-other edges cannot form a walk to the frustrated component. -/
lemma disconnectedBalance_support_disconnected :
    ¬ (signedSupportGraph _ disconnectedBalance_posSemidef.isHermitian).Connected := by
  intro h
  have hNoAdj (i : Fin 4) :
      ¬ (signedSupportGraph _ disconnectedBalance_posSemidef.isHermitian).Adj 0 i := by
    change ¬ (0 ≠ i ∧ disconnectedBalanceControl 0 i ≠ 0)
    fin_cases i <;> norm_num [disconnectedBalanceControl]
  obtain ⟨p⟩ := h 0 1
  cases p with
  | cons ha q => exact hNoAdj _ ha

/-- No sign choice can make the three negative cross entries simultaneously positive. -/
lemma disconnectedBalance_not_signBalanced :
    ¬ IsSignBalanced disconnectedBalanceControl := by
  rintro ⟨s,hs,hEq⟩
  have h12 := hEq 1 2
  have h23 := hEq 2 3
  have h13 := hEq 1 3
  rcases hs 1 with h1|h1 <;> rcases hs 2 with h2|h2 <;> rcases hs 3 with h3|h3 <;>
    norm_num [disconnectedBalanceControl,h1,h2,h3] at h12 <;>
      norm_num [disconnectedBalanceControl,h1,h2,h3] at h23 <;>
      norm_num [disconnectedBalanceControl,h1,h2,h3] at h13

end ClassicalMechanics.KuramotoNetwork
