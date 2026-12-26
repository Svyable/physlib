/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.ClassicalMechanics.Kuramoto.SignedOverlap
public import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# Weighted row certificates for joint chord energy

Scaled Gershgorin row bounds give finite overlap certificates.

## i. Overview

A positive coordinate weighting changes the matrix by diagonal
similarity. The diagonal tariff is unchanged, and each cross entry
is multiplied by the ratio of the two weights. Applying Mathlib's
Gershgorin theorem to the rescaled eigenvector bounds every eigenvalue.
For nonnegative matrices the row criterion is exactly a positive
supervector inequality.

## ii. Key results

- `eigenvalue_le_of_weightedRows`: transported Gershgorin certificate.
- `hermitian_eigenvalues_le_weightedRows`: Hermitian specialization.
- `weightedRows_le_one_iff_nonneg_mulVec`: nonnegative matrix boundary.
- `signedEnergy_nonneg_of_weightedRows`: actual positive-tree consumer.

## iii. Table of contents

- A. Scaled row certificate
- B. Nonnegative matrices
- C. Signed Kuramoto consumer

## iv. References

* S. Gershgorin, Über die Abgrenzung der Eigenwerte einer Matrix (1931).
* X. Roblot, Mathlib's `eigenvalue_mem_ball`, reused directly.
-/

@[expose] public section

open scoped Matrix

namespace ClassicalMechanics.KuramotoNetwork

/-!
## A. Scaled row certificate
-/

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The upper Gershgorin row endpoint after diagonal similarity by positive weights. -/
noncomputable def weightedRowTariff (A : Matrix n n ℝ) (v : n → ℝ) (i : n) : ℝ :=
  A i i + ∑ j ∈ Finset.univ.erase i, |A i j| * v j / v i

/-- A real eigenvalue cannot exceed a common upper bound on the positively scaled rows. -/
lemma eigenvalue_le_of_weightedRows (A : Matrix n n ℝ) (v : n → ℝ)
    (hv : ∀ i, 0 < v i) (b μ : ℝ)
    (hμ : Module.End.HasEigenvalue A.mulVecLin μ)
    (hrows : ∀ i, weightedRowTariff A v i ≤ b) : μ ≤ b := by
  classical
  obtain ⟨x,hx⟩ := hμ.exists_hasEigenvector
  let B : Matrix n n ℝ := fun i j ↦ A i j * v j / v i
  let y : n → ℝ := fun i ↦ x i / v i
  have hy0 : y ≠ 0 := by
    intro h
    apply hx.2
    funext i
    have hi := congrFun h i
    change x i / v i = 0 at hi
    exact (div_eq_zero_iff.mp hi).resolve_right (hv i).ne'
  have hy : B.mulVecLin y = μ • y := by
    funext i
    have hxi := congrFun (Module.End.mem_eigenspace_iff.mp hx.1) i
    change (∑ j, A i j * x j) = μ * x i at hxi
    change (∑ j, (A i j * v j / v i) * (x j / v j)) = μ * (x i / v i)
    calc
      _ = ∑ j, A i j * x j / v i := by
        apply Finset.sum_congr rfl
        intro j _
        field_simp [(hv i).ne',(hv j).ne'] <;> ring
      _ = (∑ j, A i j * x j) / v i := by rw [Finset.sum_div]
      _ = _ := by rw [hxi]; ring
  have hB : Module.End.HasEigenvalue B.mulVecLin μ :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hy,hy0⟩
  obtain ⟨i,hi⟩ := eigenvalue_mem_ball hB
  rw [mem_closedBall_iff_norm'] at hi
  have hd : B i i = A i i := by
    dsimp [B]
    field_simp [(hv i).ne']
  have hr : (∑ j ∈ Finset.univ.erase i, ‖B i j‖) =
      ∑ j ∈ Finset.univ.erase i, |A i j| * v j / v i := by
    apply Finset.sum_congr rfl
    intro j _
    simp [B,Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (hv i),abs_of_pos (hv j)]
  rw [hd,hr,Real.norm_eq_abs] at hi
  have hrow := hrows i
  unfold weightedRowTariff at hrow
  linarith [neg_abs_le (A i i - μ)]

/-- All Hermitian eigenvalues satisfy the same positively scaled row bound. -/
lemma hermitian_eigenvalues_le_weightedRows (A : Matrix n n ℝ) (hA : A.IsHermitian)
    (v : n → ℝ) (hv : ∀ i, 0 < v i) (b : ℝ)
    (hrows : ∀ i, weightedRowTariff A v i ≤ b) :
    ∀ i, hA.eigenvalues i ≤ b := by
  intro i
  let x : n → ℝ := WithLp.ofLp (hA.eigenvectorBasis i)
  have hx0 : x ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero i)
  have hx : A.mulVecLin x = hA.eigenvalues i • x :=
    hA.mulVec_eigenvectorBasis i
  have hμ : Module.End.HasEigenvalue A.mulVecLin (hA.eigenvalues i) :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hx,hx0⟩
  exact eigenvalue_le_of_weightedRows A v hv b _ hμ hrows

/-!
## B. Nonnegative matrices
-/

/-- Without signs, the tariff is just the matrix-vector action divided by the positive weight. -/
lemma weightedRowTariff_eq_mulVec_div (A : Matrix n n ℝ) (v : n → ℝ)
    (hv : ∀ i, 0 < v i) (hA : ∀ i j, 0 ≤ A i j) (i : n) :
    weightedRowTariff A v i = (A *ᵥ v) i / v i := by
  classical
  unfold weightedRowTariff
  change _ = (∑ j, A i j * v j) / v i
  rw [← Finset.sum_erase_add Finset.univ (fun j ↦ A i j * v j) (Finset.mem_univ i),
    add_div,Finset.sum_div]
  have hd : A i i * v i / v i = A i i := by field_simp [(hv i).ne']
  rw [hd,add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [abs_of_nonneg (hA i j)]

/-- For nonnegative matrices the unit scaled-row certificate is the positive supervector test. -/
lemma weightedRows_le_one_iff_nonneg_mulVec (A : Matrix n n ℝ) (v : n → ℝ)
    (hv : ∀ i, 0 < v i) (hA : ∀ i j, 0 ≤ A i j) :
    (∀ i, weightedRowTariff A v i ≤ 1) ↔ ∀ i, (A *ᵥ v) i ≤ v i := by
  constructor <;> intro h i
  · have hi := h i
    rw [weightedRowTariff_eq_mulVec_div A v hv hA i, div_le_iff₀ (hv i), one_mul] at hi
    exact hi
  · rw [weightedRowTariff_eq_mulVec_div A v hv hA i, div_le_iff₀ (hv i), one_mul]
    exact h i

/-!
## C. Signed Kuramoto consumer
-/

variable {ι : Type} [Fintype ι] [LinearOrder ι] (S : KuramotoNetwork ι)

/-- Positive scaled overlap tariffs at most one certify the actual signed energy
on a positive tree. -/
lemma signedEnergy_nonneg_of_weightedRows (θ : ι → ℝ) (G : SimpleGraph ι)
    (hG : G.IsTree) (root : ι)
    (p : ∀ c : S.negativePairs θ, G.Walk c.val.1 c.val.2)
    (hcover : ∀ i j, G.Adj i j ↔ edgeRep i j ∈ S.positivePairs θ)
    (v : S.negativePairs θ → ℝ) (hv : ∀ i, 0 < v i)
    (hrows : ∀ i, weightedRowTariff (S.jointGram θ p) v i ≤ 1) :
    ∀ x, 0 ≤ S.signedEnergy θ x := by
  classical
  apply (S.signedEnergy_nonneg_iff_gramEigenvalues θ G hG root p hcover).mpr
  exact hermitian_eigenvalues_le_weightedRows (S.jointGram θ p)
    (Matrix.isHermitian_mul_conjTranspose_self (S.jointChordMatrix θ p)) v hv 1 hrows

end ClassicalMechanics.KuramotoNetwork
