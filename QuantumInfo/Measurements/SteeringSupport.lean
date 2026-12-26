/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringSeven

/-!
# Stability of the hidden label budget

The triples attainable with a fixed finite number of labels form a closed set.

## i. Overview

Positive generators with fixed sum lie in a compact order interval. For a fixed
generator list, centering the zonotope expresses coverage by absolute support
inequalities. Closedness follows by projecting out the compact generator variable.

## ii. Key results

- `Steering.support_iff` eliminates the stochastic responses at any visibility.
- `Steering.fits_closed` permits simultaneous perturbations of all three settings.

## iii. Table of contents

- A. Compact generator space
- B. Centered support
- C. Closed feasibility

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

variable {n : ℕ} {A B C : HermitianMat Qubit ℂ} {t : ℝ}

/-! ## A. Compact generator space -/

/-- Positive qubit blocks with the prescribed unconditional sum. -/
def parentSet (n : ℕ) : Set (Fin n → HermitianMat Qubit ℂ) :=
  {G | (∀ i, 0 ≤ G i) ∧ (∑ i, G i) = (MState.uniform : MState Qubit).M}

lemma parent_compact (n : ℕ) : IsCompact (parentSet n) := by
  let U := (MState.uniform : MState Qubit).M
  have hc : IsClosed (parentSet n) := by
    change IsClosed ({G : Fin n → HermitianMat Qubit ℂ | 0 ≤ G} ∩
      {G | ∑ i, G i = U})
    exact (isClosed_le continuous_const continuous_id).inter
      (isClosed_eq (by fun_prop) continuous_const)
  refine (isCompact_Icc (a := (0 : Fin n → HermitianMat Qubit ℂ))
    (b := fun _ => U)).of_isClosed_subset hc ?_
  intro G hg
  refine ⟨hg.1, fun i => ?_⟩
  exact (Finset.single_le_sum (f := G) (fun j _ => hg.1 j) (Finset.mem_univ i)).trans_eq hg.2

lemma parent_nonempty (hn : 0 < n) : (parentSet n).Nonempty := by
  let j : Fin n := ⟨0, hn⟩
  refine ⟨fun i => if i = j then (MState.uniform : MState Qubit).M else 0, ?_, ?_⟩
  · intro i
    dsimp only
    split
    · exact MState.nonneg _
    · exact le_rfl
  · simp

/-! ## B. Centered support -/

/-- Twice the support of the symmetric sum of the generator segments. -/
def budget (G : Fin n → HermitianMat Qubit ℂ) (f : HermitianMat Qubit ℂ →L[ℝ] ℝ) : ℝ :=
  2 * ∑ i, |f (G i)|

lemma budget_identity {G : Fin n → HermitianMat Qubit ℂ} (hg : G ∈ parentSet n)
    (f : HermitianMat Qubit ℂ →L[ℝ] ℝ) :
    budget G f = 4 * (∑ i, max (f (G i)) 0) - f 1 := by
  have hu := congrArg f hg.2
  rw [map_sum, CPTPMap.uniform_matrix, map_smul, smul_eq_mul] at hu
  simp only [Qubit, Fintype.card_fin, Nat.cast_ofNat] at hu
  have he : ∑ i, |f (G i)| = 2 * (∑ i, max (f (G i)) 0) - ∑ i, f (G i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total 0 (f (G i)) with hi | hi
    · rw [abs_of_nonneg hi, max_eq_left hi]; ring
    · rw [abs_of_nonpos hi, max_eq_right hi]; ring
  rw [budget, he, hu]
  ring

lemma support_iff {G : Fin n → HermitianMat Qubit ℂ} (hg : G ∈ parentSet n)
    (T : HermitianMat Qubit ℂ) (v : ℝ) :
    Covered G (noisy (v • T) 1 true) ↔
      ∀ f : HermitianMat Qubit ℂ →L[ℝ] ℝ, v * f T ≤ budget G f := by
  change (∀ f : HermitianMat Qubit ℂ →L[ℝ] ℝ,
    f (noisy (v • T) 1 true) ≤ ∑ i, max (f (G i)) 0) ↔ _
  apply forall_congr'
  intro f
  rw [budget_identity hg]
  simp only [noisy, signedCoord, ↓reduceIte, one_smul, map_smul, map_add, smul_eq_mul]
  constructor <;> intro h <;> linarith

/-- Largest outward component among the three settings in a test direction. -/
def demand (A B C : HermitianMat Qubit ℂ) (f : HermitianMat Qubit ℂ →L[ℝ] ℝ) : ℝ :=
  max (f A) (max (f B) (f C))

lemma fits_support (ht : 0 ≤ t) :
    FitsLabels (t • A) (t • B) (t • C) n ↔
      ∃ G ∈ parentSet n, ∀ f, t * demand A B C f ≤ budget G f := by
  have he (f : HermitianMat Qubit ℂ →L[ℝ] ℝ) :
      t * demand A B C f = max (t * f A) (max (t * f B) (t * f C)) := by
    rw [demand, mul_max_of_nonneg _ _ ht, mul_max_of_nonneg _ _ ht]
  constructor
  · rintro ⟨G, hp, hu, ha, hb, hc⟩
    have hg : G ∈ parentSet n := ⟨hp, hu⟩
    refine ⟨G, hg, fun f => ?_⟩
    rw [he]
    exact max_le ((support_iff hg A t).mp ha f)
      (max_le ((support_iff hg B t).mp hb f) ((support_iff hg C t).mp hc f))
  · rintro ⟨G, hg, h⟩
    simp only [he, max_le_iff] at h
    exact ⟨G, hg.1, hg.2, (support_iff hg A t).mpr fun f => (h f).1,
      (support_iff hg B t).mpr fun f => (h f).2.1,
      (support_iff hg C t).mpr fun f => (h f).2.2⟩

/-! ## C. Closed feasibility -/

/-- The parameter can describe the visibility, the geometry or a simultaneous change in both. -/
lemma fits_closed {X : Type} [TopologicalSpace X] (n : ℕ)
    {F H K : X → HermitianMat Qubit ℂ} (hf : Continuous F) (hh : Continuous H)
    (hk : Continuous K) : IsClosed {x | FitsLabels (F x) (H x) (K x) n} := by
  let : CompactSpace (parentSet n) := isCompact_iff_compactSpace.mp (parent_compact n)
  let S := {p : X × (parentSet n) | ∀ f,
    demand (F p.1) (H p.1) (K p.1) f ≤ budget p.2.val f}
  have hs : IsClosed S := by
    unfold S
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro f
    unfold demand budget
    apply isClosed_le
    · fun_prop
    apply Continuous.mul
    · exact continuous_const
    refine continuous_finsetSum (f := fun i (p : X × parentSet n) => |f (p.2.val i)|)
      Finset.univ ?_
    intro i _
    exact (f.continuous.comp ((continuous_apply i).comp
      (continuous_subtype_val.comp continuous_snd))).abs
  have he : {x | FitsLabels (F x) (H x) (K x) n} = Prod.fst '' S := by
    ext x
    have ht := fits_support (A := F x) (B := H x) (C := K x) (n := n) zero_le_one
    simp only [one_smul, one_mul] at ht
    rw [Set.mem_ofPred_eq, ht]
    constructor
    · rintro ⟨G, hg, he⟩
      exact ⟨(x, ⟨G, hg⟩), he, rfl⟩
    · rintro ⟨⟨y, G⟩, hy, rfl⟩
      exact ⟨G.val, G.property, hy⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace S hs

end Steering
