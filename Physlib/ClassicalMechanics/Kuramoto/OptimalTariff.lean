/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.ClassicalMechanics.Kuramoto.WeightedOverlap

/-!
# Optimal scaled absolute-row certificates

The infimum of positive scaled-row bounds is the norm of the entrywise absolute matrix.

## i. Overview

For Hermitian matrices with nonnegative diagonal the row certificate
prices the entrywise absolute matrix. A finite positive vector
constructed by summing powers of a strict rescaling certifies every
rate above that matrix's operator norm. Conversely scaled Gershgorin
bounds both signs of its eigenvalues. The infimum characterization
does not assert that the infimum is attained.

## ii. Key results

- `norm_le_of_weightedRows`: two-sided spectral certificate.
- `exists_positive_supervector_of_norm_lt`: finite power construction.
- `optimalRowBound_eq_norm_abs`: exact infimum.

## iii. Table of contents

- A. Spectral lower bound
- B. Finite positive supervectors
- C. Exact infimum of row bounds

## iv. References

* Classical Collatz-Wielandt characterization.
* Mathlib's Gershgorin theorem, via
  `Physlib.ClassicalMechanics.Kuramoto.WeightedOverlap`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace ClassicalMechanics.KuramotoNetwork

variable {n : Type*} [Fintype n] [DecidableEq n]

/-!
## A. Spectral lower bound
-/

/-- Entrywise absolute values, not the operator absolute value. -/
noncomputable def entrywiseAbsMatrix (A : Matrix n n ℝ) : Matrix n n ℝ :=
  fun i j ↦ |A i j|

omit [Fintype n] [DecidableEq n] in
/-- Entrywise absolute values preserve real Hermitian symmetry. -/
lemma entrywiseAbsMatrix_hermitian (A : Matrix n n ℝ) (hA : A.IsHermitian) :
    (entrywiseAbsMatrix A).IsHermitian := by
  change (entrywiseAbsMatrix A)ᴴ = _
  ext i j
  have h := congrFun (congrFun (show Aᴴ = A from hA) i) j
  simp only [Matrix.conjTranspose_apply,star_trivial] at h
  simp only [Matrix.conjTranspose_apply,star_trivial,entrywiseAbsMatrix,h]

/-- Absolute row tariffs are unchanged when the diagonal was already nonnegative. -/
lemma weightedRowTariff_entrywiseAbs (A : Matrix n n ℝ)
    (hd : ∀ i, 0 ≤ A i i) (v : n → ℝ) (i : n) :
    weightedRowTariff (entrywiseAbsMatrix A) v i = weightedRowTariff A v i := by
  simp [weightedRowTariff,entrywiseAbsMatrix,abs_of_nonneg (hd i)]

/-- For a real Hermitian matrix with nonnegative diagonal the scaled row certificate
bounds the operator norm, not only the largest eigenvalue. -/
lemma norm_le_of_weightedRows (A : Matrix n n ℝ) (hA : A.IsHermitian)
    (hd : ∀ i, 0 ≤ A i i) (v : n → ℝ) (hv : ∀ i, 0 < v i)
    (b : ℝ) (hb : 0 ≤ b) (hrows : ∀ i, weightedRowTariff A v i ≤ b) :
    ‖A‖ ≤ b := by
  classical
  have hn : ‖A‖ = ‖hA.eigenvalues‖ := by
    conv_lhs => rw [hA.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
      Matrix.l2_opNorm_diagonal]
    rfl
  rw [hn,pi_norm_le_iff_of_nonneg hb]
  intro i
  rw [Real.norm_eq_abs]
  have hu := hermitian_eigenvalues_le_weightedRows A hA v hv b hrows i
  have hnegRows (j : n) : weightedRowTariff (-A) v j ≤ b := by
    have hi := hrows j
    simp only [weightedRowTariff,Matrix.neg_apply,abs_neg] at hi ⊢
    linarith [hd j]
  let x : n → ℝ := WithLp.ofLp (hA.eigenvectorBasis i)
  have hx0 : x ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero i)
  have hx : A.mulVecLin x = hA.eigenvalues i • x := hA.mulVec_eigenvectorBasis i
  have hμ : Module.End.HasEigenvalue A.mulVecLin (hA.eigenvalues i) :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hx,hx0⟩
  have hmap : (-A).mulVecLin = -A.mulVecLin := by
    apply LinearMap.ext
    intro z
    funext j
    change (∑ k, (-A j k) * z k) = -(∑ k, A j k * z k)
    simp only [neg_mul,Finset.sum_neg_distrib]
  have hμneg : Module.End.HasEigenvalue (-A).mulVecLin (-hA.eigenvalues i) := by
    rw [hmap,Module.End.hasEigenvalue_neg_iff,neg_neg]
    exact hμ
  have hl := eigenvalue_le_of_weightedRows (-A) v hv b _ hμneg hnegRows
  exact abs_le.mpr ⟨by linarith,hu⟩

/-!
## B. Finite positive supervectors
-/

/-- Every rate strictly exceeding the operator norm of a nonnegative matrix
admits a positive supervector, obtained by a finite geometric sum. -/
lemma exists_positive_supervector_of_norm_lt (A : Matrix n n ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (r : ℝ) (hr : ‖A‖ < r) :
    ∃ v : n → ℝ, (∀ i, 0 < v i) ∧ ∀ i, (A *ᵥ v) i ≤ r * v i := by
  classical
  have hrpos := (norm_nonneg A).trans_lt hr
  let M : Matrix n n ℝ := r⁻¹ • A
  have hMnorm : ‖M‖ < 1 := by
    calc
      ‖M‖ = ‖A‖ / r := by
        rw [show M = r⁻¹ • A by rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hrpos)]
        ring
      _ < 1 := (div_lt_one₀ hrpos).mpr hr
  have hMEntry (i j : n) : 0 ≤ M i j := by
    change 0 ≤ r⁻¹ * A i j
    exact mul_nonneg (inv_nonneg.mpr hrpos.le) (hA i j)
  let w : n → ℝ := fun _ ↦ 1
  let step (k : ℕ) : n → ℝ := M^k *ᵥ w
  have hzero : step 0 = w := by simp [step]
  have hrec (k : ℕ) : M *ᵥ step k = step (k+1) := by
    simp only [step,pow_succ',Matrix.mulVec_mulVec]
  have hstep (k : ℕ) : ∀ i, 0 ≤ step k i := by
    induction k with
    | zero => rw [hzero]; intro i; exact zero_le_one
    | succ k ih =>
      intro i
      rw [← hrec k]
      change 0 ≤ ∑ j, M i j * step k j
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hMEntry i j) (ih j)
  let W : ℝ := ‖WithLp.toLp 2 w‖
  have hW : 0 ≤ W := norm_nonneg _
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one
    (show 0 < 1/(W+1) by positivity) hMnorm
  let N := k+1
  have hpow : ‖M‖^N ≤ ‖M‖^k := by
    dsimp [N]
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) hMnorm.le
  have hprod : ‖M‖^N * W ≤ 1 := by
    calc
      _ ≤ (1/(W+1))*W := mul_le_mul_of_nonneg_right (hpow.trans hk.le) hW
      _ = W/(W+1) := by ring
      _ ≤ 1 := (div_le_iff₀ (by positivity : 0 < W+1)).mpr (by linarith)
  have htail : ‖WithLp.toLp 2 (step N)‖ ≤ 1 := by
    calc
      _ ≤ ‖M^N‖ * W := Matrix.l2_opNorm_mulVec (M^N) w
      _ ≤ ‖M‖^N * W := mul_le_mul_of_nonneg_right (norm_pow_le' M (Nat.zero_lt_succ k)) hW
      _ ≤ 1 := hprod
  have htailEntry (i : n) : step N i ≤ 1 := by
    have hi := PiLp.norm_apply_le (WithLp.toLp 2 (step N)) i
    have hi' : |step N i| ≤ ‖WithLp.toLp 2 (step N)‖ := by
      simpa only [Real.norm_eq_abs] using hi
    exact (le_abs_self _).trans (hi'.trans htail)
  let v : n → ℝ := ∑ j ∈ Finset.range N, step j
  have hv (i : n) : 0 < v i := by
    change 0 < (∑ j ∈ Finset.range N, step j) i
    rw [Finset.sum_apply]
    have h0 := Finset.single_le_sum (fun j _ ↦ hstep j i)
      (Finset.mem_range.mpr (Nat.zero_lt_succ k))
    rw [hzero] at h0
    exact zero_lt_one.trans_le h0
  have hMv : M *ᵥ v = ∑ j ∈ Finset.range N, step (j+1) := by
    change M.mulVecLin (∑ j ∈ Finset.range N, step j) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hrec j
  have htel : M *ᵥ v + w = v + step N := by
    rw [hMv]
    have hs := Finset.sum_range_succ' step N
    rw [Finset.sum_range_succ,hzero] at hs
    exact hs.symm
  refine ⟨v,hv,fun i ↦ ?_⟩
  have hi := congrFun htel i
  change (M *ᵥ v) i + 1 = v i + step N i at hi
  have hle : (M *ᵥ v) i ≤ v i := by linarith [htailEntry i]
  have hm := mul_le_mul_of_nonneg_left hle hrpos.le
  rw [show M = r⁻¹ • A by rfl,Matrix.smul_mulVec] at hm
  change r * (r⁻¹ * (A *ᵥ v) i) ≤ r * v i at hm
  rwa [← mul_assoc,mul_inv_cancel₀ hrpos.ne',one_mul] at hm

/-!
## C. Exact infimum of row bounds
-/

/-- Nonnegative common upper bounds achievable with strictly positive row weights.
The nonnegative restriction makes the empty index case well-defined. -/
def positiveRowBounds (A : Matrix n n ℝ) : Set ℝ :=
  {b | 0 ≤ b ∧ ∃ v : n → ℝ, (∀ i, 0 < v i) ∧
    ∀ i, weightedRowTariff A v i ≤ b}

/-- Every rate strictly above the entrywise absolute operator norm is achievable. -/
lemma positiveRowBounds_of_norm_abs_lt (A : Matrix n n ℝ)
    (hd : ∀ i, 0 ≤ A i i) (r : ℝ) (hr : ‖entrywiseAbsMatrix A‖ < r) :
    r ∈ positiveRowBounds A := by
  have hN (i j : n) : 0 ≤ entrywiseAbsMatrix A i j := abs_nonneg _
  obtain ⟨v,hv,hs⟩ := exists_positive_supervector_of_norm_lt
    (entrywiseAbsMatrix A) hN r hr
  refine ⟨(norm_nonneg _).trans hr.le,v,hv,fun i ↦ ?_⟩
  rw [← weightedRowTariff_entrywiseAbs A hd v i,
    weightedRowTariff_eq_mulVec_div _ v hv hN i,div_le_iff₀ (hv i)]
  exact hs i

/-- Each achievable common upper bound is at least the entrywise absolute norm. -/
lemma positiveRowBounds_norm_abs_le (A : Matrix n n ℝ) (hA : A.IsHermitian)
    (hd : ∀ i, 0 ≤ A i i) {b : ℝ} (hb : b ∈ positiveRowBounds A) :
    ‖entrywiseAbsMatrix A‖ ≤ b := by
  obtain ⟨hb,v,hv,hrows⟩ := hb
  apply norm_le_of_weightedRows (entrywiseAbsMatrix A)
    (entrywiseAbsMatrix_hermitian A hA) (fun i ↦ abs_nonneg _) v hv b hb
  intro i
  rw [weightedRowTariff_entrywiseAbs A hd v i]
  exact hrows i

/-- The optimal positive scaled-row tariff equals the entrywise absolute operator norm.
Only the infimum, not attainment at that value, is asserted. -/
lemma optimalRowBound_eq_norm_abs (A : Matrix n n ℝ) (hA : A.IsHermitian)
    (hd : ∀ i, 0 ≤ A i i) :
    sInf (positiveRowBounds A) = ‖entrywiseAbsMatrix A‖ := by
  have hbelow : BddBelow (positiveRowBounds A) :=
    ⟨‖entrywiseAbsMatrix A‖,fun _ hb ↦ positiveRowBounds_norm_abs_le A hA hd hb⟩
  have hne : (positiveRowBounds A).Nonempty :=
    ⟨‖entrywiseAbsMatrix A‖+1,positiveRowBounds_of_norm_abs_lt A hd _ (by linarith)⟩
  refine le_antisymm ?_ (le_csInf hne fun _ hb ↦ positiveRowBounds_norm_abs_le A hA hd hb)
  by_contra! h
  let r := (sInf (positiveRowBounds A) + ‖entrywiseAbsMatrix A‖)/2
  have hr : ‖entrywiseAbsMatrix A‖ < r := by dsimp [r]; linarith
  have hmem := positiveRowBounds_of_norm_abs_lt A hd r hr
  have hle := csInf_le hbelow hmem
  dsimp [r] at hle
  linarith

variable {ι : Type} [Fintype ι] [LinearOrder ι] (S : KuramotoNetwork ι)

/-- In particular the optimal absolute-row tariff of the actual chord Gram
is its entrywise absolute operator norm. -/
lemma optimalJointGramTariff_eq_norm_abs (θ : ι → ℝ) {G : SimpleGraph ι}
    (p : ∀ c : S.negativePairs θ, G.Walk c.val.1 c.val.2) :
    sInf (positiveRowBounds (S.jointGram θ p)) =
      ‖entrywiseAbsMatrix (S.jointGram θ p)‖ := by
  classical
  apply optimalRowBound_eq_norm_abs _
    (Matrix.isHermitian_mul_conjTranspose_self (S.jointChordMatrix θ p))
  intro i
  change 0 ≤ (S.jointChordMatrix θ p * (S.jointChordMatrix θ p)ᴴ) i i
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply,star_trivial]
  exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _

end ClassicalMechanics.KuramotoNetwork
