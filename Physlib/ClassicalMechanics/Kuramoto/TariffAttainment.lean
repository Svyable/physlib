/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.ClassicalMechanics.Kuramoto.OptimalTariff

/-!
# Attainment of the optimal scaled absolute-row tariff

A positive supervector exists at the norm of a finite nonnegative symmetric matrix.

## i. Overview

Taking absolute values of a norm-attaining Hermitian eigenvector
gives a nonnegative eigenvector at the operator norm. Among
nonnegative feasible supervectors choose one with maximal positive
support. If it has a zero block, symmetry and feasibility disconnect
that block. A norm-attaining vector of the restricted block extends
by zero to a feasible vector, giving a strict increase of support.
Thus a strictly positive feasible vector exists, including for
reducible matrices.

## ii. Key results

- `exists_nonnegative_eigenvector_norm`: nonnegative top mode.
- `exists_positive_supervector_at_norm`: finite support augmentation.
- `optimalRowBound_mem`: positive weights attain the optimal tariff.
- `optimalJointGramTariff_attained`: actual Gram consumer.

## iii. Table of contents

- A. Nonnegative top mode
- B. Maximal-support augmentation
- C. Attainment of the scaled row tariff

## iv. References

* Classical Perron-Frobenius and Collatz-Wielandt theory.
* The finite infimum characterization in
  `Physlib.ClassicalMechanics.Kuramoto.OptimalTariff`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace ClassicalMechanics.KuramotoNetwork

variable {n : Type*} [Fintype n] [DecidableEq n]

/-!
## A. Nonnegative top mode
-/

/-- A finite nonempty real symmetric nonnegative matrix has a nonzero nonnegative
eigenvector at its operator norm. -/
lemma exists_nonnegative_eigenvector_norm [Nonempty n] (A : Matrix n n ℝ)
    (hA : A.IsHermitian) (hN : ∀ i j, 0 ≤ A i j) :
    ∃ u : n → ℝ, u ≠ 0 ∧ (∀ i, 0 ≤ u i) ∧ A *ᵥ u = ‖A‖ • u := by
  classical
  have hn : ‖A‖ = ‖hA.eigenvalues‖ := by
    conv_lhs => rw [hA.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
      Matrix.l2_opNorm_diagonal]
    rfl
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun i ↦ ‖hA.eigenvalues i‖) Finset.univ_nonempty
  have heq : |hA.eigenvalues i| = ‖A‖ := by
    rw [← Real.norm_eq_abs,hn]
    exact le_antisymm (norm_le_pi_norm _ i)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ hi j (Finset.mem_univ j))
  let x : n → ℝ := WithLp.ofLp (hA.eigenvectorBasis i)
  have hx0 : x ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero i)
  have hx : A *ᵥ x = hA.eigenvalues i • x := hA.mulVec_eigenvectorBasis i
  let u : n → ℝ := fun j ↦ |x j|
  have hu0 : u ≠ 0 := by
    intro h
    apply hx0
    funext j
    have hj := congrFun h j
    change |x j| = 0 at hj
    exact abs_eq_zero.mp hj
  have hu (j : n) : 0 ≤ u j := abs_nonneg _
  have hle (j : n) : ‖A‖ * u j ≤ (A *ᵥ u) j := by
    have hj := congrFun hx j
    change (∑ k, A j k * x k) = hA.eigenvalues i * x j at hj
    calc
      _ = |hA.eigenvalues i * x j| := by simp [u,abs_mul,heq]
      _ = |∑ k, A j k * x k| := by rw [hj]
      _ ≤ ∑ k, |A j k * x k| := by
        simpa only [Real.norm_eq_abs] using
          (norm_sum_le Finset.univ (fun k ↦ A j k * x k))
      _ = _ := by
        change _ = ∑ k, A j k * u k
        exact Finset.sum_congr rfl fun k _ ↦ by simp [u,abs_mul,abs_of_nonneg (hN j k)]
  have hnorm := (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (A.l2_opNorm_mulVec u)
  rw [EuclideanSpace.real_norm_sq_eq,mul_pow,EuclideanSpace.real_norm_sq_eq,
    Finset.mul_sum] at hnorm
  change (∑ j, ((A *ᵥ u) j)^2) ≤ ∑ j, ‖A‖^2 * (u j)^2 at hnorm
  have hleSq (j : n) : ‖A‖^2 * (u j)^2 ≤ ((A *ᵥ u) j)^2 := by
    rw [← mul_pow]
    exact (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (hu j))
      ((mul_nonneg (norm_nonneg _) (hu j)).trans (hle j))).mpr (hle j)
  refine ⟨u,hu0,hu,?_⟩
  funext j
  change (A *ᵥ u) j = ‖A‖ * u j
  by_contra hne
  have hlt : ‖A‖ * u j < (A *ᵥ u) j := lt_of_le_of_ne (hle j) (fun h ↦ hne h.symm)
  have hltSq : ‖A‖^2 * (u j)^2 < ((A *ᵥ u) j)^2 := by
    rw [← mul_pow]
    exact (sq_lt_sq₀ (mul_nonneg (norm_nonneg _) (hu j))
      ((mul_nonneg (norm_nonneg _) (hu j)).trans (hle j))).mpr hlt
  exact (not_lt_of_ge hnorm) (Finset.sum_lt_sum (fun k _ ↦ hleSq k)
    ⟨j,Finset.mem_univ _,hltSq⟩)

/-!
## B. Maximal-support augmentation
-/

/-- A strictly positive supervector attains the norm of any finite real symmetric
nonnegative matrix, whether or not its support is connected. -/
lemma exists_positive_supervector_at_norm (A : Matrix n n ℝ)
    (hA : A.IsHermitian) (hN : ∀ i j, 0 ≤ A i j) :
    ∃ v : n → ℝ, (∀ i, 0 < v i) ∧ ∀ i, (A *ᵥ v) i ≤ ‖A‖ * v i := by
  classical
  let good (v : n → ℝ) := (∀ i, 0 ≤ v i) ∧ ∀ i, (A *ᵥ v) i ≤ ‖A‖ * v i
  let supp (v : n → ℝ) := Finset.univ.filter fun i ↦ 0 < v i
  let counts := (Finset.range (Fintype.card n + 1)).filter
    fun k ↦ ∃ v : n → ℝ, good v ∧ (supp v).card = k
  have hcount (v : n → ℝ) (hv : good v) : (supp v).card ∈ counts := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ?_,v,hv,rfl⟩
    have hle := Finset.card_le_univ (supp v)
    omega
  have hzgood : good (0 : n → ℝ) := by
    constructor
    · intro i; exact le_rfl
    · intro i; simp
  have hn : counts.Nonempty := ⟨_,hcount 0 hzgood⟩
  obtain ⟨v,hv,hvCard⟩ := (Finset.mem_filter.mp (Finset.max'_mem counts hn)).2
  have hmax (w : n → ℝ) (hw : good w) : (supp w).card ≤ (supp v).card := by
    rw [hvCard]
    exact Finset.le_max' _ _ (hcount w hw)
  refine ⟨v,fun i ↦ ?_,hv.2⟩
  by_contra! hvi
  have hi : v i = 0 := le_antisymm hvi (hv.1 i)
  have hsym (a b : n) : A a b = A b a := by
    have hab := congrFun (congrFun (show Aᴴ = A from hA) b) a
    simpa only [Matrix.conjTranspose_apply,star_trivial] using hab
  have hcross (a b : n) (ha : v a = 0) (hb : 0 < v b) : A a b = 0 := by
    have hh := hv.2 a
    rw [ha,mul_zero] at hh
    change (∑ j, A a j * v j) ≤ 0 at hh
    have hs := Finset.single_le_sum (fun j _ ↦ mul_nonneg (hN a j) (hv.1 j))
      (Finset.mem_univ b)
    have hz := le_antisymm (hs.trans hh) (mul_nonneg (hN a b) (hv.1 b))
    exact (mul_eq_zero.mp hz).resolve_right hb.ne'
  let Z := {a : n // v a = 0}
  let _ : Nonempty Z := ⟨⟨i,hi⟩⟩
  let B : Matrix Z Z ℝ := fun a b ↦ A a.val b.val
  have hB : B.IsHermitian := by
    change Bᴴ = B
    ext a b
    rw [Matrix.conjTranspose_apply,star_trivial]
    exact hsym b.val a.val
  obtain ⟨y,hy0,hy,hyEq⟩ := exists_nonnegative_eigenvector_norm B hB
    (fun a b ↦ hN a.val b.val)
  let w (a : n) : ℝ := if h : v a = 0 then y ⟨a,h⟩ else 0
  have hw (a : n) : 0 ≤ w a := by
    unfold w
    split_ifs
    · exact hy _
    · exact le_rfl
  have hw0 : w ≠ 0 := by
    intro h
    apply hy0
    funext z
    have hz := congrFun h z.val
    simpa only [w,dite_eq_left z.property,Pi.zero_apply] using hz
  have hAw : A *ᵥ w = ‖B‖ • w := by
    funext a
    change (∑ j, A a j * w j) = ‖B‖ * w a
    by_cases ha : v a = 0
    · let a₀ : Z := ⟨a,ha⟩
      have heq := congrFun hyEq a₀
      change (∑ j : Z, A a j.val * y j) = ‖B‖ * y a₀ at heq
      calc
        _ = ∑ j ∈ Finset.univ.filter (fun j ↦ v j = 0), A a j * w j := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro j _ hj
          have hnj : v j ≠ 0 := by simpa using hj
          simp [w,hnj]
        _ = ∑ j : Z, A a j.val * w j.val :=
          Finset.sum_subtype (p := fun j : n ↦ v j = 0) _ (by simp)
            (fun j ↦ A a j * w j)
        _ = ∑ j : Z, A a j.val * y j := by
          apply Finset.sum_congr rfl
          intro j _
          simp only [w,dite_eq_left j.property]
          exact congrArg (fun q : Z ↦ A a q.val * y q) (Subtype.ext rfl)
        _ = _ := by rw [heq]; simp only [w,dite_eq_left ha,a₀]
    · have hap : 0 < v a := lt_of_le_of_ne (hv.1 a) (Ne.symm ha)
      rw [show w a = 0 by simp [w,ha],mul_zero]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : v j = 0
      · rw [hsym a j,hcross j a hj hap,zero_mul]
      · simp [w,hj]
  have hnormW : 0 < ‖WithLp.toLp 2 w‖ := by
    apply norm_pos_iff.mpr
    intro hz
    apply hw0
    apply (WithLp.equiv 2 _).symm.injective
    simpa using hz
  have hBnorm : ‖B‖ ≤ ‖A‖ := by
    have h := A.l2_opNorm_mulVec w
    rw [hAw] at h
    rw [WithLp.toLp_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg B)] at h
    exact (mul_le_mul_iff_right₀ hnormW).mp (by simpa only [mul_comm] using h)
  have hwgood : good w := by
    refine ⟨hw,fun j ↦ ?_⟩
    rw [hAw]
    exact mul_le_mul_of_nonneg_right hBnorm (hw j)
  have hVG : good (v+w) := by
    refine ⟨fun j ↦ add_nonneg (hv.1 j) (hw j),fun j ↦ ?_⟩
    rw [Matrix.mulVec_add]
    change (A *ᵥ v) j + (A *ᵥ w) j ≤ ‖A‖ * (v j + w j)
    rw [mul_add]
    exact add_le_add (hv.2 j) (hwgood.2 j)
  have hsub : supp v ⊆ supp (v+w) := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      add_pos_of_pos_of_nonneg (Finset.mem_filter.mp hj).2 (hw j)⟩
  have hyNZ : ∃ z : Z, y z ≠ 0 := by
    by_contra! h
    apply hy0
    funext z
    exact h z
  obtain ⟨z,hz⟩ := hyNZ
  have hnew : z.val ∈ supp (v+w) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    change 0 < v z.val + w z.val
    rw [z.property,zero_add]
    simpa only [w,dite_eq_left z.property] using lt_of_le_of_ne (hy z) hz.symm
  have hold : z.val ∉ supp v := by simp [supp,z.property]
  have hstrict : supp v ⊂ supp (v+w) :=
    (Finset.ssubset_iff_of_subset hsub).mpr ⟨z.val,hnew,hold⟩
  exact (not_lt_of_ge (hmax (v+w) hVG)) (Finset.card_lt_card hstrict)

/-!
## C. Attainment of the scaled row tariff
-/

/-- The optimal absolute-row bound is attained by strictly positive weights. -/
lemma optimalRowBound_mem (A : Matrix n n ℝ) (hA : A.IsHermitian)
    (hd : ∀ i, 0 ≤ A i i) : ‖entrywiseAbsMatrix A‖ ∈ positiveRowBounds A := by
  have hN (i j : n) : 0 ≤ entrywiseAbsMatrix A i j := abs_nonneg _
  obtain ⟨v,hv,hs⟩ := exists_positive_supervector_at_norm (entrywiseAbsMatrix A)
    (entrywiseAbsMatrix_hermitian A hA) hN
  refine ⟨norm_nonneg _,v,hv,fun i ↦ ?_⟩
  rw [← weightedRowTariff_entrywiseAbs A hd v i,
    weightedRowTariff_eq_mulVec_div _ v hv hN i,div_le_iff₀ (hv i)]
  exact hs i

/-- In particular the exact infimum is a feasible bound. -/
lemma optimalRowBound_attained (A : Matrix n n ℝ) (hA : A.IsHermitian)
    (hd : ∀ i, 0 ≤ A i i) : sInf (positiveRowBounds A) ∈ positiveRowBounds A := by
  rw [optimalRowBound_eq_norm_abs A hA hd]
  exact optimalRowBound_mem A hA hd

variable {ι : Type} [Fintype ι] [LinearOrder ι] (S : KuramotoNetwork ι)

/-- Every actual joint chord Gram attains its optimal absolute-row tariff. -/
lemma optimalJointGramTariff_attained (θ : ι → ℝ) {G : SimpleGraph ι}
    (p : ∀ c : S.negativePairs θ, G.Walk c.val.1 c.val.2) :
    sInf (positiveRowBounds (S.jointGram θ p)) ∈ positiveRowBounds (S.jointGram θ p) := by
  classical
  apply optimalRowBound_attained _
    (Matrix.isHermitian_mul_conjTranspose_self (S.jointChordMatrix θ p))
  intro i
  change 0 ≤ (S.jointChordMatrix θ p * (S.jointChordMatrix θ p)ᴴ) i i
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply,star_trivial]
  exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _

end ClassicalMechanics.KuramotoNetwork
