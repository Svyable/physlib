/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.ClassicalMechanics.Kuramoto.TariffAttainment
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Sign balance and the exact absolute-row premium

A connected positive semidefinite signed matrix has zero cancellation premium
precisely when signs can be switched to make every entry nonnegative.

## i. Overview

The optimal absolute-row certificate pays the norm of the
entrywise absolute matrix. Sign switching is a diagonal isometry
and therefore preserves the norm. Conversely, if the two norms
coincide, take an actual top eigenvector of the signed matrix.
Its absolute values give a nonnegative eigenvector of the
absolute matrix by Euclidean norm equality. Connected support
forces all coordinates to be nonzero. Equality in every row
then forces the signs to align.

## ii. Key results

- `norm_le_norm_entrywiseAbs`: absolute-row norm dominates.
- `norm_eq_abs_of_signBalanced`: sign-switch sufficiency.
- `signBalanced_of_norm_eq_abs`: connected converse.
- `norm_eq_abs_iff_signBalanced`: exact characterization.

## iii. Table of contents

- A. Sign switching and norm equality
- B. Connected converse

## iv. References

* Classical signed-graph balance and Perron comparison.
* The attained absolute-row tariff in
  `Physlib.ClassicalMechanics.Kuramoto.TariffAttainment`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace ClassicalMechanics.KuramotoNetwork

variable {n : Type*}

/-!
## A. Sign switching and norm equality
-/

/-- A sign choice switches a matrix to its entrywise absolute values. -/
def IsSignBalanced (A : Matrix n n ℝ) : Prop :=
  ∃ s : n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
    ∀ i j, s i * A i j * s j = |A i j|

/-- Off-diagonal support graph of a real Hermitian matrix. -/
def signedSupportGraph (A : Matrix n n ℝ) (hA : A.IsHermitian) : SimpleGraph n where
  Adj i j := i ≠ j ∧ A i j ≠ 0
  symm := ⟨by
    intro i j h
    refine ⟨fun he ↦ h.1 he.symm,?_⟩
    have ha := congrFun (congrFun (show Aᴴ = A from hA) i) j
    simp only [Matrix.conjTranspose_apply,star_trivial] at ha
    rw [ha]
    exact h.2⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

variable [Fintype n] [DecidableEq n]

/-- The actual signed norm cannot exceed the attained absolute-row norm. -/
lemma norm_le_norm_entrywiseAbs (A : Matrix n n ℝ) (hA : A.IsHermitian)
    (hd : ∀ i, 0 ≤ A i i) : ‖A‖ ≤ ‖entrywiseAbsMatrix A‖ := by
  obtain ⟨hb,v,hv,hrows⟩ := optimalRowBound_mem A hA hd
  exact norm_le_of_weightedRows A hA hd v hv _ hb hrows

/-- A sign-balanced Hermitian matrix with nonnegative diagonal has zero premium. -/
lemma norm_eq_abs_of_signBalanced (A : Matrix n n ℝ) (hA : A.IsHermitian)
    (hd : ∀ i, 0 ≤ A i i) (hsB : IsSignBalanced A) :
    ‖entrywiseAbsMatrix A‖ = ‖A‖ := by
  classical
  obtain ⟨s,hs,hSwitch⟩ := hsB
  let D : Matrix n n ℝ := Matrix.diagonal s
  have hD : ‖D‖ ≤ 1 := by
    rw [show D = Matrix.diagonal s by rfl,Matrix.l2_opNorm_diagonal,
      pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rcases hs i with h|h <;> simp [h]
  have hConj : entrywiseAbsMatrix A = D*A*D := by
    ext i j
    change |A i j| = (D*A*D) i j
    rw [show D = Matrix.diagonal s by rfl,Matrix.mul_diagonal,Matrix.diagonal_mul]
    exact (hSwitch i j).symm
  refine le_antisymm ?_ (norm_le_norm_entrywiseAbs A hA hd)
  rw [hConj]
  calc
    _ ≤ ‖D*A‖ * ‖D‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖A‖ * 1 := by
      apply mul_le_mul _ hD (norm_nonneg _) (norm_nonneg _)
      refine (Matrix.l2_opNorm_mul D A).trans ?_
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hD (norm_nonneg A)
    _ = _ := mul_one _

/-!
## B. Connected converse
-/

omit [DecidableEq n] in
private lemma eq_of_nonnegative_le_euclidean_norm_le (a b : n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i)
    (hn : ‖WithLp.toLp 2 b‖ ≤ ‖WithLp.toLp 2 a‖) : a = b := by
  classical
  have hSq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hn
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq] at hSq
  change (∑ i, (b i)^2) ≤ ∑ i, (a i)^2 at hSq
  have hp (i : n) : (a i)^2 ≤ (b i)^2 :=
    (sq_le_sq₀ (ha i) ((ha i).trans (hab i))).mpr (hab i)
  have heq := le_antisymm (Finset.sum_le_sum fun i _ ↦ hp i) hSq
  funext i
  exact (sq_eq_sq₀ (ha i) ((ha i).trans (hab i))).mp
    ((Finset.sum_eq_sum_iff_of_le fun j _ ↦ hp j).mp heq i (Finset.mem_univ _))

/-- On connected support, zero cancellation premium forces a sign switching of a
positive semidefinite real matrix. -/
lemma signBalanced_of_norm_eq_abs (A : Matrix n n ℝ) (hP : A.PosSemidef)
    (hConn : (signedSupportGraph A hP.isHermitian).Connected)
    (hEq : ‖entrywiseAbsMatrix A‖ = ‖A‖) : IsSignBalanced A := by
  classical
  let _ : Nonempty n := hConn.nonempty
  let hA := hP.isHermitian
  let B := entrywiseAbsMatrix A
  let r := ‖A‖
  have hn : ‖A‖ = ‖hA.eigenvalues‖ := by
    conv_lhs => rw [hA.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
      Matrix.l2_opNorm_diagonal]
    rfl
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun i ↦ ‖hA.eigenvalues i‖) Finset.univ_nonempty
  have hμabs : ‖hA.eigenvalues i‖ = ‖A‖ := by
    rw [hn]
    exact le_antisymm (norm_le_pi_norm _ i)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ hi j (Finset.mem_univ j))
  have hμ : hA.eigenvalues i = r := by
    have hp : 0 ≤ hA.eigenvalues i := hP.eigenvalues_nonneg i
    simpa only [Real.norm_eq_abs,abs_of_nonneg hp] using hμabs
  let x : n → ℝ := WithLp.ofLp (hA.eigenvectorBasis i)
  have hx0 : x ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero i)
  have hx : A *ᵥ x = r • x := by
    rw [← hμ]
    exact hA.mulVec_eigenvectorBasis i
  let u : n → ℝ := fun j ↦ |x j|
  have hu (j : n) : 0 ≤ u j := abs_nonneg _
  have hcomp (j : n) : r * u j ≤ (B *ᵥ u) j := by
    have hj := congrFun hx j
    change (∑ k, A j k * x k) = r * x j at hj
    calc
      _ = |r*x j| := by simp [u,abs_mul,abs_of_nonneg (norm_nonneg A),r]
      _ = |∑ k, A j k * x k| := by rw [hj]
      _ ≤ ∑ k, |A j k * x k| := by
        simpa only [Real.norm_eq_abs] using (norm_sum_le Finset.univ (fun k ↦ A j k * x k))
      _ = _ := by
        change _ = ∑ k, |A j k| * |x k|
        exact Finset.sum_congr rfl fun k _ ↦ abs_mul _ _
  have hBn : ‖WithLp.toLp 2 (B *ᵥ u)‖ ≤ ‖WithLp.toLp 2 (r • u)‖ := by
    have h := B.l2_opNorm_mulVec u
    change ‖WithLp.toLp 2 (B *ᵥ u)‖ ≤ ‖B‖ * ‖WithLp.toLp 2 u‖ at h
    rw [show ‖B‖ = r from hEq] at h
    rw [WithLp.toLp_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg A)]
    exact h
  have hB : B *ᵥ u = r • u :=
    (eq_of_nonnegative_le_euclidean_norm_le (r • u) (B *ᵥ u)
      (fun j ↦ mul_nonneg (norm_nonneg A) (hu j)) hcomp hBn).symm
  have hprop {a b : n} (hab : (signedSupportGraph A hA).Adj a b) (ha : u a = 0) :
      u b = 0 := by
    have hs := congrFun hB a
    change (∑ j, B a j * u j) = r * u a at hs
    rw [ha,mul_zero] at hs
    have hsingle : B a b * u b ≤ ∑ j, B a j * u j :=
      Finset.single_le_sum (fun j _ ↦ mul_nonneg (show 0 ≤ B a j from abs_nonneg _) (hu j))
        (Finset.mem_univ b)
    have hz : B a b * u b = 0 :=
      le_antisymm (hsingle.trans_eq hs) (mul_nonneg (abs_nonneg _) (hu b))
    change a ≠ b ∧ A a b ≠ 0 at hab
    exact (mul_eq_zero.mp hz).resolve_left (abs_ne_zero.mpr hab.2)
  have hWalk {a b : n} (p : (signedSupportGraph A hA).Walk a b) : u a = 0 → u b = 0 := by
    induction p with
    | nil => exact id
    | cons hadj q ih => intro ha; exact ih (hprop hadj ha)
  have huPos (j : n) : 0 < u j := by
    by_contra! hj
    have hz : u j = 0 := le_antisymm hj (hu j)
    apply hx0
    funext k
    exact abs_eq_zero.mp (hWalk (Classical.choice (hConn j k)) hz)
  let s (j : n) : ℝ := if 0 ≤ x j then 1 else -1
  have hs (j : n) : s j = 1 ∨ s j = -1 := by unfold s; split_ifs <;> simp
  have hxrepr (j : n) : x j = s j * u j := by
    by_cases h : 0 ≤ x j
    · simp [s,u,h,abs_of_nonneg h]
    · simp [s,u,h,abs_of_neg (lt_of_not_ge h)]
  have hxsign (j : n) : s j * x j = u j := by
    by_cases h : 0 ≤ x j
    · simp [s,u,h,abs_of_nonneg h]
    · simp [s,u,h,abs_of_neg (lt_of_not_ge h)]
  have hterm (j k : n) : s j * A j k * s k ≤ |A j k| := by
    rcases hs j with h|h <;> rcases hs k with q|q <;>
      norm_num [h,q] <;> first | exact le_abs_self _ | exact neg_le_abs _
  refine ⟨s,hs,fun j k ↦ ?_⟩
  have hsum : (∑ a, s j * A j a * s a * u a) = ∑ a, |A j a| * u a := by
    have hj := congrFun hx j
    change (∑ a, A j a * x a) = r * x j at hj
    have hbj := congrFun hB j
    change (∑ a, |A j a| * u a) = r * u j at hbj
    calc
      _ = s j * ∑ a, A j a * x a := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [hxrepr a]; ring
      _ = r * (s j * x j) := by rw [hj]; ring
      _ = _ := by rw [hxsign j,hbj]
  have htermEq := (Finset.sum_eq_sum_iff_of_le fun a _ ↦
    mul_le_mul_of_nonneg_right (hterm j a) (hu a)).mp hsum k (Finset.mem_univ k)
  exact mul_right_cancel₀ (huPos k).ne' htermEq

/-- Connected positive semidefinite support has zero cancellation premium
if and only if it is sign balanced. -/
lemma norm_eq_abs_iff_signBalanced (A : Matrix n n ℝ) (hP : A.PosSemidef)
    (hConn : (signedSupportGraph A hP.isHermitian).Connected) :
    ‖entrywiseAbsMatrix A‖ = ‖A‖ ↔ IsSignBalanced A :=
  ⟨signBalanced_of_norm_eq_abs A hP hConn,
    norm_eq_abs_of_signBalanced A hP.isHermitian (fun i ↦ hP.diag_nonneg (i:=i))⟩

end ClassicalMechanics.KuramotoNetwork
