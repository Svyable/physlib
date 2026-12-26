/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.ClassicalMechanics.Kuramoto.WeightedOverlapCritical
public import Physlib.ClassicalMechanics.Kuramoto.WeightedOverlapRegression

/-!
# The actual critical-tree Gram and scaled-row obstruction

The physical critical network realizes the algebraic signed projection.

## i. Overview

The three chords are indexed explicitly. Walk incidence and the
actual positive stiffnesses give their Gram entries. Reversing the
middle chord orientation makes the Gram the signed projection from
the weighted-row regression. Absolute row endpoints are unchanged
by this reorientation and the index equivalence.

## ii. Key results

- `criticalGram_signedProjection`: exact actual Gram reindexing.
- `criticalGram_eigenvalues_le_one`: actual spectral boundary.
- `criticalJointChordNorm_eq_one`: the boundary is attained.
- `criticalGram_no_positive_weights`: physical scaled-row converse failure.

## iii. Table of contents

- A. Actual chord walks
- B. Exact Gram and tariff transport

## iv. References

The physical critical network and signed projection are from
`Physlib.ClassicalMechanics.Kuramoto.WeightedOverlapCritical` and
`Physlib.ClassicalMechanics.Kuramoto.WeightedOverlapRegression`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace ClassicalMechanics.KuramotoNetwork

/-!
## A. Actual chord walks
-/

/-- Exact set of the actual positive tree's increasing pairs. -/
lemma criticalPositivePairs_eq :
    criticalNetwork.positivePairs criticalPhases = insert (0,1) criticalLongEdges := by
  ext e
  rcases e with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [positivePairs,orientedPairs,criticalNetwork_stiffness,criticalLongEdges,
      criticalChords]

/-- Exact set of the three negatively stiff chords. -/
lemma criticalNegativePairs_eq :
    criticalNetwork.negativePairs criticalPhases = criticalChords := by
  ext e
  rcases e with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [negativePairs,orientedPairs,criticalNetwork_stiffness,criticalLongEdges,
      criticalChords]

/-- The chords indexed in increasing endpoint order. -/
noncomputable def criticalChordOf (i : Fin 3) : criticalNetwork.negativePairs criticalPhases :=
  ⟨if i = 0 then (1,3) else if i = 1 then (1,5) else (3,5), by
    rw [criticalNegativePairs_eq]
    fin_cases i <;> decide⟩

/-- Inverse indexing of the three actual chords. -/
def criticalChordIndex (c : criticalNetwork.negativePairs criticalPhases) : Fin 3 :=
  if c.val = (1,3) then 0 else if c.val = (1,5) then 1 else 2

/-- Explicit index equivalence, with no enumeration hidden in the model. -/
noncomputable def criticalChordEquiv : Fin 3 ≃ criticalNetwork.negativePairs criticalPhases where
  toFun := criticalChordOf
  invFun := criticalChordIndex
  left_inv := by intro i; fin_cases i <;> norm_num [criticalChordOf,criticalChordIndex]
  right_inv := by
    intro c
    apply Subtype.ext
    have hc : c.val ∈ criticalChords := by
      simpa only [criticalNegativePairs_eq] using c.property
    simp only [criticalChords,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with h|h|h <;> simp [criticalChordOf,criticalChordIndex,h]

private lemma criticalChord_stiffness (i : Fin 3) :
    criticalNetwork.stiffness criticalPhases (criticalChordOf i).val.1
      (criticalChordOf i).val.2 = -(1/3) := by
  fin_cases i <;> norm_num [criticalChordOf,criticalNetwork_stiffness,criticalLongEdges,
    criticalChords]

/-- Walk through the root from leaf one to leaf three. -/
def criticalWalk13 : criticalTree.Walk 1 3 :=
  .cons (v := 0) (by norm_num [criticalTree,edgeRep,criticalLongEdges])
    (.cons (v := 2) (by norm_num [criticalTree,edgeRep,criticalLongEdges])
      (.cons (by norm_num [criticalTree,edgeRep,criticalLongEdges]) .nil))

/-- Walk through the root from leaf one to leaf five. -/
def criticalWalk15 : criticalTree.Walk 1 5 :=
  .cons (v := 0) (by norm_num [criticalTree,edgeRep,criticalLongEdges])
    (.cons (v := 4) (by norm_num [criticalTree,edgeRep,criticalLongEdges])
      (.cons (by norm_num [criticalTree,edgeRep,criticalLongEdges]) .nil))

/-- Walk between the two long arms. -/
def criticalWalk35 : criticalTree.Walk 3 5 :=
  .cons (v := 2) (by norm_num [criticalTree,edgeRep,criticalLongEdges])
    (.cons (v := 0) (by norm_num [criticalTree,edgeRep,criticalLongEdges])
      (.cons (v := 4) (by norm_num [criticalTree,edgeRep,criticalLongEdges])
        (.cons (by norm_num [criticalTree,edgeRep,criticalLongEdges]) .nil)))

/-- Indexed walk in the actual positive tree. -/
noncomputable def criticalIndexedWalk (i : Fin 3) :
    criticalTree.Walk (criticalChordOf i).val.1 (criticalChordOf i).val.2 := by
  by_cases h0 : i = 0
  · subst i
    exact criticalWalk13
  · by_cases h1 : i = 1
    · subst i
      exact criticalWalk15
    · have h2 : i = 2 := by fin_cases i <;> simp_all
      subst i
      exact criticalWalk35

/-- An actual positive-tree walk for every negative chord. -/
noncomputable def criticalDetour (c : criticalNetwork.negativePairs criticalPhases) :
    criticalTree.Walk c.val.1 c.val.2 :=
  (show criticalChordOf (criticalChordEquiv.symm c) = c from
    criticalChordEquiv.apply_symm_apply c) ▸ criticalIndexedWalk (criticalChordEquiv.symm c)

/-- Cut potentials realizing a unit increasing drop on each actual positive edge. -/
noncomputable def criticalEdgePotential (e : Fin 6 × Fin 6) (i : Fin 6) : ℝ :=
  if (e = (0,1) ∧ i = 1) ∨ (e = (0,2) ∧ (i = 2 ∨ i = 3)) ∨
      (e = (2,3) ∧ i = 3) ∨ (e = (0,4) ∧ (i = 4 ∨ i = 5)) ∨
      (e = (4,5) ∧ i = 5) then 0 else 1

private lemma criticalEdgePotential_drop (e f : Fin 6 × Fin 6)
    (he : e ∈ criticalNetwork.positivePairs criticalPhases)
    (hf : f ∈ criticalNetwork.positivePairs criticalPhases) :
    criticalEdgePotential e f.1 - criticalEdgePotential e f.2 = if f = e then 1 else 0 := by
  rw [criticalPositivePairs_eq] at he hf
  simp only [criticalLongEdges,Finset.mem_insert,Finset.mem_singleton] at he hf
  rcases he with rfl|rfl|rfl|rfl|rfl <;> rcases hf with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [criticalEdgePotential]

/-- Incidence is the endpoint difference of the corresponding unit-drop cut potential.
This avoids evaluating the dependent walk representation itself. -/
lemma criticalIncidence_eq_drop (c : criticalNetwork.negativePairs criticalPhases)
    (e : criticalNetwork.positivePairs criticalPhases) :
    walkIncidence (criticalDetour c) e.val =
      criticalEdgePotential e.val c.val.1 - criticalEdgePotential e.val c.val.2 := by
  classical
  have htel := sum_walkIncidence (criticalDetour c)
    (criticalNetwork.positivePairs criticalPhases) (criticalEdgePotential e.val)
    (fun i j ha ↦ (criticalNetwork_positive_support i j).mp ha)
  have hs : (∑ f : criticalNetwork.positivePairs criticalPhases,
      walkIncidence (criticalDetour c) f.val *
        (criticalEdgePotential e.val f.val.1 - criticalEdgePotential e.val f.val.2)) =
      walkIncidence (criticalDetour c) e.val := by
    rw [Finset.sum_eq_single e]
    · rw [criticalEdgePotential_drop e.val e.val e.property e.property,ite_eq_left rfl,mul_one]
    · intro f _ hne
      have hv : f.val ≠ e.val := fun h ↦ hne (Subtype.ext h)
      rw [criticalEdgePotential_drop e.val f.val e.property f.property,ite_eq_right hv,mul_zero]
    · simp
  rw [hs] at htel
  exact htel

/-!
## B. Exact Gram and tariff transport
-/

/-- Reversal sign for the middle chord. -/
noncomputable def criticalOrientation (i : Fin 3) : ℝ := if i = 1 then -1 else 1

private lemma abs_criticalOrientation (i : Fin 3) : |criticalOrientation i| = 1 := by
  fin_cases i <;> norm_num [criticalOrientation]

/-- Under the explicit orientation change the actual chord Gram is the signed projection. -/
lemma criticalGram_signedProjection (i j : Fin 3) :
    criticalOrientation i *
      criticalNetwork.jointGram criticalPhases criticalDetour
        (criticalChordOf i) (criticalChordOf j) * criticalOrientation j =
      signedProjectionControl i j := by
  classical
  rw [criticalNetwork.jointGram_apply,criticalChord_stiffness i,criticalChord_stiffness j]
  simp only [neg_neg]
  rw [← pow_two,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/3)]
  simp_rw [criticalIncidence_eq_drop]
  let f (e : Fin 6 × Fin 6) : ℝ :=
    (criticalEdgePotential e (criticalChordOf i).val.1 -
      criticalEdgePotential e (criticalChordOf i).val.2) *
    (criticalEdgePotential e (criticalChordOf j).val.1 -
      criticalEdgePotential e (criticalChordOf j).val.2) /
        criticalNetwork.stiffness criticalPhases e.1 e.2
  have hf : (∑ e : criticalNetwork.positivePairs criticalPhases, f e.val) =
      ∑ e ∈ criticalNetwork.positivePairs criticalPhases, f e :=
    Finset.sum_attach (criticalNetwork.positivePairs criticalPhases) f
  change criticalOrientation i * ((1/3 : ℝ) *
    ∑ e : criticalNetwork.positivePairs criticalPhases, f e.val) * criticalOrientation j = _
  rw [hf,criticalPositivePairs_eq]
  fin_cases i <;> fin_cases j <;>
    norm_num [f,criticalOrientation,signedProjectionControl,criticalEdgePotential,
      criticalChordOf,criticalLongEdges,Finset.sum_insert,criticalNetwork_stiffness,
      criticalChords]

private lemma criticalGram_diag (i : Fin 3) :
    criticalNetwork.jointGram criticalPhases criticalDetour
      (criticalChordOf i) (criticalChordOf i) = signedProjectionControl i i := by
  have h := criticalGram_signedProjection i i
  fin_cases i <;> norm_num [criticalOrientation,signedProjectionControl] at h ⊢ <;> linarith

private lemma criticalGram_abs (i j : Fin 3) :
    |criticalNetwork.jointGram criticalPhases criticalDetour
      (criticalChordOf i) (criticalChordOf j)| = |signedProjectionControl i j| := by
  have h := congrArg abs (criticalGram_signedProjection i j)
  simpa only [abs_mul,abs_criticalOrientation,one_mul,mul_one] using h

/-- Weighted row tariffs are unchanged by reindexing and reversing the middle chord. -/
lemma criticalGram_weightedRow (v : criticalNetwork.negativePairs criticalPhases → ℝ)
    (i : Fin 3) :
    weightedRowTariff (criticalNetwork.jointGram criticalPhases criticalDetour)
      v (criticalChordOf i) =
      weightedRowTariff signedProjectionControl (fun j ↦ v (criticalChordOf j)) i := by
  classical
  have hs : (∑ c : criticalNetwork.negativePairs criticalPhases,
      |criticalNetwork.jointGram criticalPhases criticalDetour (criticalChordOf i) c| *
        v c / v (criticalChordOf i)) =
      ∑ j : Fin 3, |signedProjectionControl i j| * v (criticalChordOf j) /
        v (criticalChordOf i) := by
    calc
      _ = ∑ j : Fin 3,
          |criticalNetwork.jointGram criticalPhases criticalDetour
            (criticalChordOf i) (criticalChordOf j)| * v (criticalChordOf j) /
              v (criticalChordOf i) :=
        (Fintype.sum_equiv criticalChordEquiv _ _ fun j ↦ rfl).symm
      _ = _ := Finset.sum_congr rfl fun j _ ↦ by rw [criticalGram_abs i j]
  rw [weightedRowTariff,weightedRowTariff,criticalGram_diag,
    Finset.sum_erase_eq_sub (Finset.mem_univ (criticalChordOf i)),
    Finset.sum_erase_eq_sub (Finset.mem_univ i),hs,criticalGram_abs i i]

/-- The actual positive-tree Gram eigenvalues all lie at or below the unit boundary. -/
lemma criticalGram_eigenvalues_le_one :
    ∀ i, (Matrix.isHermitian_mul_conjTranspose_self
      (criticalNetwork.jointChordMatrix criticalPhases criticalDetour)).eigenvalues i ≤ 1 :=
  (criticalNetwork.signedEnergy_nonneg_iff_gramEigenvalues criticalPhases
    criticalTree criticalTree_isTree 0 criticalDetour criticalNetwork_positive_support).mp
      criticalNetwork_energy_nonneg

/-- The actual joint chord operator attains unit norm, not merely an upper bound. -/
lemma criticalJointChordNorm_eq_one :
    ‖criticalNetwork.jointChordMatrix criticalPhases criticalDetour‖ = 1 := by
  have hle := (criticalNetwork.signedEnergy_nonneg_iff_jointNorm criticalPhases
    criticalTree criticalTree_isTree 0 criticalDetour criticalNetwork_positive_support).mp
      criticalNetwork_energy_nonneg
  refine le_antisymm hle ?_
  by_contra! hlt
  obtain ⟨x,hx,hnull⟩ := criticalNetwork_nonconstant_null
  have hp := criticalNetwork.signedEnergy_pos_of_jointNorm_lt criticalPhases x
    criticalTree criticalTree_isTree criticalDetour criticalNetwork_positive_support
    ⟨1,3,hx⟩ hlt
  rw [hnull] at hp
  exact (lt_irrefl _) hp

/-- The physically realized Gram has no strictly positive scaled absolute-row certificate. -/
lemma criticalGram_no_positive_weights :
    ¬ ∃ v : criticalNetwork.negativePairs criticalPhases → ℝ, (∀ i, 0 < v i) ∧
      ∀ i, weightedRowTariff (criticalNetwork.jointGram criticalPhases criticalDetour) v i ≤ 1 := by
  rintro ⟨v,hv,hrows⟩
  apply signedProjection_no_positive_weights
  refine ⟨fun i ↦ v (criticalChordOf i),fun i ↦ hv _,fun i ↦ ?_⟩
  rw [← criticalGram_weightedRow v i]
  exact hrows _

end ClassicalMechanics.KuramotoNetwork
